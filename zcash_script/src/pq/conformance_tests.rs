//! Conformance cases for the draft ZIP's rules on spending a PQ output, at Bonsai's key and
//! signature sizes.
//!
//! Each case takes the steps a node takes: [`SpendingInput::scan`] finds the body, and
//! [`eval_script`] runs the body on the arguments under the input's [`CheckBudget`]. Checking
//! the body against the output's commitment, and computing the digest a signature signs, are
//! the caller's steps, so these cases leave them out.
//!
//! A stand-in checker replaces Bonsai. It requires Bonsai's key and signature sizes, and it
//! accepts a signature that is the key repeated to [`SIGNATURE_BYTES`] bytes, followed by the
//! hash type byte.

use alloc::{vec, vec::Vec};
use core::num::NonZeroUsize;

use super::{
    check_tests::push, eval_script, signature_check_count, CheckBudget, Error, SignatureChecker,
    SpendingInput, MAX_ARGUMENT_BYTES, MAX_BODY_BYTES, MAX_INPUT_CHECKS, MAX_INPUT_SCRIPT_BYTES,
    MAX_STACK_BYTES, OP_CHECKPQSIG, OP_CHECKPQSIGADD, OP_CHECKPQSIGVERIFY, SIGHASH_ALL,
};
use crate::{interpreter, script};

/// The size of a Bonsai public key.
const PUBLIC_KEY_BYTES: usize = 40;
/// The size of a Bonsai signature, without its hash type byte.
const SIGNATURE_BYTES: usize = 7_812;
/// What each check costs from an input's check budget: one Bonsai signature.
const CHECK_BYTES: NonZeroUsize = NonZeroUsize::new(SIGNATURE_BYTES).unwrap();

const OP_0: u8 = 0x00;
const OP_1: u8 = 0x51;
const OP_5: u8 = 0x55;
const OP_IF: u8 = 0x63;
const OP_NOTIF: u8 = 0x64;
const OP_ENDIF: u8 = 0x68;
const OP_RETURN: u8 = 0x6a;
const OP_TOALTSTACK: u8 = 0x6b;
const OP_2DROP: u8 = 0x6d;
const OP_DROP: u8 = 0x75;
const OP_DUP: u8 = 0x76;
const OP_NIP: u8 = 0x77;
const OP_EQUALVERIFY: u8 = 0x88;
const OP_NUMEQUAL: u8 = 0x9c;

/// Checks signatures as Bonsai would, with the stand-in signature scheme.
struct StandIn;

impl SignatureChecker for StandIn {
    fn check_signature(
        &self,
        signature: &[u8],
        public_key: &[u8],
        _: &script::Code,
    ) -> Result<bool, interpreter::Error> {
        if public_key.len() != PUBLIC_KEY_BYTES {
            return Err(interpreter::Error::PubKeyType);
        }
        if signature.is_empty() {
            return Ok(false);
        }
        if signature.len() != SIGNATURE_BYTES + 1 {
            return Err(interpreter::Error::PqSignatureSize);
        }
        Ok(signature[..SIGNATURE_BYTES]
            .iter()
            .eq(public_key.iter().cycle().take(SIGNATURE_BYTES)))
    }

    fn check_lock_time(&self, _: i64) -> bool {
        false
    }
}

/// A distinct, well-formed key.
fn key(id: u8) -> Vec<u8> {
    (0..PUBLIC_KEY_BYTES as u8)
        .map(|i| id.wrapping_mul(41).wrapping_add(i))
        .collect()
}

/// The stand-in signature by `key`, naming `hash_type`.
fn sign(key: &[u8], hash_type: u8) -> Vec<u8> {
    key.iter()
        .copied()
        .cycle()
        .take(SIGNATURE_BYTES)
        .chain([hash_type])
        .collect()
}

/// An input script that pushes `arguments`, bottom of the stack first, then `body`.
fn input_script(arguments: &[Vec<u8>], body: &[u8]) -> Vec<u8> {
    let mut input: Vec<u8> = arguments.iter().flat_map(|item| push(item)).collect();
    input.extend(push(body));
    input
}

/// The check budget of an input script of `input_bytes`.
fn check_budget(input_bytes: usize) -> CheckBudget {
    CheckBudget::new(input_bytes, CHECK_BYTES)
}

/// Scans `input` and runs the body it reveals on its arguments, under its check budget.
fn spend_with(input: &[u8], checker: &dyn SignatureChecker) -> Result<bool, Error> {
    let scanned = SpendingInput::scan(input)?;
    eval_script(
        scanned.arguments(),
        &script::Code(scanned.body().to_vec()),
        checker,
        check_budget(scanned.input_bytes()),
    )
}

fn spend_raw(input: &[u8]) -> Result<bool, Error> {
    spend_with(input, &StandIn)
}

fn spend(arguments: &[Vec<u8>], body: &[u8]) -> Result<bool, Error> {
    spend_raw(&input_script(arguments, body))
}

/// The interpreter error a spend failed with, if it failed with one.
fn interpreter_error(result: Result<bool, Error>) -> Option<interpreter::Error> {
    match result {
        Err(Error::Script(script::Error::Interpreter(_, error))) => Some(error),
        _ => None,
    }
}

/// `<key> OP_CHECKPQSIG`, the draft ZIP's single-key body.
fn single_key_body(key: &[u8]) -> Vec<u8> {
    let mut body = push(key);
    body.push(OP_CHECKPQSIG);
    body
}

/// `<K1> OP_CHECKPQSIG <K2> OP_CHECKPQSIGADD ... <Kn> OP_CHECKPQSIGADD <k> OP_NUMEQUAL`, the
/// draft ZIP's k-of-n threshold body.
fn threshold_body(keys: &[Vec<u8>], required: u8) -> Vec<u8> {
    let mut body = Vec::new();
    for (index, key) in keys.iter().enumerate() {
        body.extend(push(key));
        body.push(if index == 0 {
            OP_CHECKPQSIG
        } else {
            OP_CHECKPQSIGADD
        });
    }
    body.extend(push(&[required]));
    body.push(OP_NUMEQUAL);
    body
}

/// The arguments for [`threshold_body`]: one slot per key, in reverse order of the keys, each
/// the signature of a signer or an empty item.
fn threshold_arguments(keys: &[Vec<u8>], signs: impl Fn(usize) -> bool) -> Vec<Vec<u8>> {
    (0..keys.len())
        .rev()
        .map(|index| {
            if signs(index) {
                sign(&keys[index], SIGHASH_ALL)
            } else {
                Vec::new()
            }
        })
        .collect()
}

/// Each checking opcode, the empty and non-empty signatures it takes, and the keys it reads.
#[test]
fn checking_opcodes_and_signatures() {
    let key1 = key(1);
    let checksig_body = single_key_body(&key1);
    let verify_body = [push(&key1), vec![OP_CHECKPQSIGVERIFY, OP_1]].concat();
    let add_body = [
        vec![OP_0],
        push(&key1),
        vec![OP_CHECKPQSIGADD, OP_1, OP_NUMEQUAL],
    ]
    .concat();

    for (label, body) in [
        ("OP_CHECKPQSIG", &checksig_body),
        ("OP_CHECKPQSIGVERIFY", &verify_body),
        ("OP_CHECKPQSIGADD", &add_body),
    ] {
        let good = sign(&key1, SIGHASH_ALL);
        assert_eq!(
            spend(core::slice::from_ref(&good), body),
            Ok(true),
            "{label} accepts a valid signature"
        );

        // A non-empty signature that fails is fatal under every opcode.
        let mut flipped = good.clone();
        flipped[100] ^= 0x01;
        let short = [vec![1; SIGNATURE_BYTES - 1], vec![SIGHASH_ALL]].concat();
        for (name, bad, expected) in [
            (
                "wrong key",
                sign(&key(2), SIGHASH_ALL),
                Some(interpreter::Error::PqNullFail),
            ),
            ("bit-flipped", flipped, Some(interpreter::Error::PqNullFail)),
            (
                "one byte short",
                short,
                Some(interpreter::Error::PqSignatureSize),
            ),
            (
                "hash type 0x02",
                sign(&key1, 0x02),
                Some(interpreter::Error::SigHashNotAll),
            ),
            (
                "hash type 0x81",
                sign(&key1, 0x81),
                Some(interpreter::Error::SigHashNotAll),
            ),
        ] {
            assert_eq!(
                interpreter_error(spend(&[bad], body)),
                expected,
                "{label} must reject a signature with the {name}"
            );
        }
        // A byte that is no hash type at all fails its strict decoding.
        for hash_type in [0x00, 0xff] {
            assert!(
                matches!(
                    interpreter_error(spend(&[sign(&key1, hash_type)], body)),
                    Some(interpreter::Error::SignatureEncoding(_))
                ),
                "{label} must reject hash type {hash_type:#04x}"
            );
        }
    }

    // An empty signature is free and false: OP_CHECKPQSIG pushes an empty item,
    // OP_CHECKPQSIGVERIFY fails, and OP_CHECKPQSIGADD keeps `n`.
    let checksig_pushes_empty =
        [push(&key1), vec![OP_CHECKPQSIG, OP_0, OP_EQUALVERIFY, OP_1]].concat();
    assert_eq!(spend(&[vec![]], &checksig_pushes_empty), Ok(true));
    assert_eq!(spend(&[vec![]], &checksig_body), Ok(false));
    assert_eq!(
        interpreter_error(spend(&[vec![]], &verify_body)),
        Some(interpreter::Error::Verify)
    );
    let add_keeps_n = [
        vec![OP_5],
        push(&key1),
        vec![OP_CHECKPQSIGADD, OP_5, OP_EQUALVERIFY, OP_1],
    ]
    .concat();
    assert_eq!(spend(&[vec![]], &add_keeps_n), Ok(true));

    // A key of any other length fails, even with an empty signature.
    for key_bytes in [0, 1, PUBLIC_KEY_BYTES - 1, PUBLIC_KEY_BYTES + 1] {
        let body = [
            push(&vec![1; key_bytes]),
            vec![OP_CHECKPQSIG, OP_DROP, OP_1],
        ]
        .concat();
        assert_eq!(
            interpreter_error(spend(&[vec![]], &body)),
            Some(interpreter::Error::PubKeyType),
            "a {key_bytes}-byte key"
        );
    }

    // OP_CHECKPQSIGADD reads `n` as a minimally encoded number of at most four bytes, and
    // its result may take five: -1 + 1 = 0, 0 + 1 = 1, 127 + 1 = 128 and 2^31 - 1 + 1 = 2^31.
    let add_equals = |expected: &[u8]| {
        [
            push(&key1),
            vec![OP_CHECKPQSIGADD],
            push(expected),
            vec![OP_EQUALVERIFY, OP_1],
        ]
        .concat()
    };
    for (n, expected) in [
        (&[0x81][..], &[][..]),
        (&[], &[0x01]),
        (&[0x7f], &[0x80, 0x00]),
        (&[0xff, 0xff, 0xff, 0x7f], &[0x00, 0x00, 0x00, 0x80, 0x00]),
    ] {
        assert_eq!(
            spend(
                &[sign(&key1, SIGHASH_ALL), n.to_vec()],
                &add_equals(expected)
            ),
            Ok(true),
            "{n:?} + 1"
        );
    }
    let add_drop = [push(&key1), vec![OP_CHECKPQSIGADD, OP_DROP, OP_1]].concat();
    for bad_n in [&[0u8, 0, 0, 0, 1][..], &[0x00], &[0x01, 0x00], &[0x80]] {
        assert!(
            matches!(
                interpreter_error(spend(&[vec![], bad_n.to_vec()], &add_drop)),
                Some(interpreter::Error::Num(_))
            ),
            "n = {bad_n:?}"
        );
    }
}

/// The rules on the input script, the limits of evaluation, and the opcodes a body may use.
#[test]
fn input_script_limits_and_opcodes() {
    // An input script must push a body. The body may be empty, but the stack must still end
    // with exactly one item.
    assert_eq!(spend_raw(&[]), Err(Error::MissingBody));
    assert_eq!(spend(&[vec![1]], &[]), Ok(true));
    assert_eq!(
        spend(&[], &[]),
        Err(Error::Script(script::Error::CleanStack))
    );

    // Only pushes, each in its shortest encoding, and none cut short.
    let drop_body = [OP_DROP, OP_1];
    for (bad_prefix, expected) in [
        (vec![OP_DROP], Error::NotPushOnly),
        // A one-byte push of 1, which OP_1 pushes.
        (vec![0x01, 0x01], Error::PushEncoding),
        // OP_PUSHDATA1 for 75 bytes, and OP_PUSHDATA2 for 255.
        ([&[0x4c, 75][..], &[0x55; 75]].concat(), Error::PushEncoding),
        (
            [&[0x4d, 0xff, 0x00][..], &[0x55; 255]].concat(),
            Error::PushEncoding,
        ),
    ] {
        let input = [bad_prefix, push(&drop_body)].concat();
        assert_eq!(spend_raw(&input), Err(expected));
    }
    assert_eq!(spend_raw(&[0x4c, 0x05, 0xaa]), Err(Error::TruncatedPush));

    // Arguments of up to 7,813 bytes, a signature and its hash type.
    assert_eq!(MAX_ARGUMENT_BYTES, SIGNATURE_BYTES + 1);
    for (bytes, expected) in [
        (MAX_ARGUMENT_BYTES - 1, Ok(true)),
        (MAX_ARGUMENT_BYTES, Ok(true)),
        (MAX_ARGUMENT_BYTES + 1, Err(Error::PushSize)),
    ] {
        assert_eq!(spend(&[vec![9; bytes]], &drop_body), expected, "{bytes}");
    }

    // A body of up to 10,000 bytes.
    let sized_body = |total: usize| {
        let mut body = vec![OP_0, OP_IF];
        for _ in 0..19 {
            body.extend(push(&[0xee; 520]));
        }
        let rest = total - body.len() - 2;
        body.extend(push(&vec![0xee; rest - 1]));
        body.extend([OP_ENDIF, OP_1]);
        assert_eq!(body.len(), total);
        body
    };
    assert_eq!(spend(&[], &sized_body(MAX_BODY_BYTES - 1)), Ok(true));
    assert_eq!(spend(&[], &sized_body(MAX_BODY_BYTES)), Ok(true));
    assert_eq!(
        spend(&[], &sized_body(MAX_BODY_BYTES + 1)),
        Err(Error::Script(script::Error::ScriptSize(Some(
            MAX_BODY_BYTES + 1
        ))))
    );

    // Exactly one item on the main stack at the end; the alternate stack may hold any.
    let clean_stack = Err(Error::Script(script::Error::CleanStack));
    assert_eq!(spend(&[vec![1]], &[OP_DROP]), clean_stack);
    assert_eq!(spend(&[], &[OP_1, OP_1]), clean_stack);
    assert_eq!(spend(&[], &[OP_1, OP_TOALTSTACK, OP_1]), Ok(true));

    // OP_IF and OP_NOTIF take only an empty item or 0x01.
    for opcode in [OP_IF, OP_NOTIF] {
        let body = [opcode, OP_ENDIF, OP_1];
        assert_eq!(spend(&[vec![]], &body), Ok(true));
        assert_eq!(spend(&[vec![1]], &body), Ok(true));
        for other in [vec![0], vec![2], vec![0x80], vec![1, 0]] {
            assert_eq!(
                interpreter_error(spend(&[other.clone()], &body)),
                Some(interpreter::Error::PqMinimalIf),
                "{opcode:#x} with {other:?}"
            );
        }
    }

    // Pushes the body executes are minimal. A push of more than 520 bytes fails even where
    // it does not execute.
    assert_eq!(
        interpreter_error(spend(&[], &[0x01, 0x01])),
        Some(interpreter::Error::MinimalData)
    );
    assert_eq!(
        spend(&[], &[OP_0, OP_IF, 0x4c, 0x01, 0x55, OP_ENDIF, OP_1]),
        Ok(true)
    );
    assert_eq!(spend(&[], &push(&[0x55; 520])), Ok(true));
    for body in [
        push(&[0x55; 521]),
        [&[OP_0, OP_IF][..], &push(&[0x55; 521]), &[OP_ENDIF, OP_1]].concat(),
    ] {
        assert!(matches!(
            spend(&[], &body),
            Err(Error::Script(script::Error::Opcode(
                crate::opcode::Error::PushSize(_)
            )))
        ));
    }

    // The legacy signature opcodes fail executed or not, but their bytes may appear in data.
    for (opcode, expected) in [
        (0xac, interpreter::Error::PqLegacyCheckSig),
        (0xad, interpreter::Error::PqLegacyCheckSig),
        (0xae, interpreter::Error::PqMultisig),
        (0xaf, interpreter::Error::PqMultisig),
    ] {
        assert_eq!(
            interpreter_error(spend(&[], &[OP_1, opcode])),
            Some(expected.clone())
        );
        assert_eq!(
            interpreter_error(spend(&[], &[OP_0, OP_IF, opcode, OP_ENDIF, OP_1])),
            Some(expected)
        );
        let mut key_with_opcode = key(1);
        key_with_opcode[0] = opcode;
        assert_eq!(
            spend(&[], &[push(&key_with_opcode), vec![OP_DROP, OP_1]].concat()),
            Ok(true)
        );
    }

    // Today's disabled opcodes, OP_VERIF and OP_VERNOTIF fail even where they do not execute.
    // OP_RETURN fails only where it executes, and the upgradable NOPs do nothing.
    for opcode in [0x65, 0x66, 0x7e, 0xab] {
        assert!(
            matches!(
                spend(&[], &[OP_0, OP_IF, opcode, OP_ENDIF, OP_1]),
                Err(Error::Script(_))
            ),
            "{opcode:#x}"
        );
    }
    assert_eq!(
        interpreter_error(spend(&[], &[OP_1, OP_RETURN])),
        Some(interpreter::Error::OpReturn)
    );
    assert_eq!(
        spend(&[], &[OP_0, OP_IF, OP_RETURN, OP_ENDIF, OP_1]),
        Ok(true)
    );
    for nop in [0xb0, 0xb2, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9] {
        assert_eq!(spend(&[], &[OP_1, nop]), Ok(true), "{nop:#x}");
    }

    // At most 201 operations, the PQ checking opcodes included where they do not execute.
    assert_eq!(
        spend(&[], &[vec![0x61; 201], vec![OP_1]].concat()),
        Ok(true)
    );
    assert_eq!(
        interpreter_error(spend(&[], &[vec![0x61; 202], vec![OP_1]].concat())),
        Some(interpreter::Error::OpCount)
    );
    let skipped_checks = |count: usize| {
        [
            &[OP_0, OP_IF][..],
            &vec![OP_CHECKPQSIG; count],
            &[OP_ENDIF, OP_1],
        ]
        .concat()
    };
    assert_eq!(spend(&[], &skipped_checks(199)), Ok(true));
    assert_eq!(
        interpreter_error(spend(&[], &skipped_checks(200))),
        Some(interpreter::Error::OpCount)
    );

    // At most 1 MiB on the main and alternate stacks together. The arguments are a pad and
    // three signature-sized items. The body copies the items to 134 of them, ten on the
    // alternate stack, then drops all but the pad.
    let copy_to_both_stacks = [
        &[0x6f; 4][..], // 4 OP_3DUP: [pad, 15 items]
        &[0x6b; 10],    // 10 OP_TOALTSTACK: [pad, 5 items], alternate [10 items]
        &[0x6f; 39],    // 39 OP_3DUP: [pad, 122 items], alternate [10 items]
        &[0x6e; 1],     // OP_2DUP: [pad, 124 items], alternate [10 items]
        &[0x6d; 62],    // 62 OP_2DROP: [pad], alternate [10 items]
        &[0x6c; 10],    // 10 OP_FROMALTSTACK: [pad, 10 items]
        &[0x6d; 5],     // 5 OP_2DROP: [pad]
    ]
    .concat();
    for (total, expected) in [
        (MAX_STACK_BYTES, None),
        (MAX_STACK_BYTES + 1, Some(interpreter::Error::StackBytes)),
    ] {
        let pad = total - 134 * MAX_ARGUMENT_BYTES;
        let mut arguments = vec![vec![3u8; pad]];
        arguments.extend(vec![vec![3u8; MAX_ARGUMENT_BYTES]; 3]);
        let result = spend(&arguments, &copy_to_both_stacks);
        assert_eq!(interpreter_error(result.clone()), expected, "{total} bytes");
        if expected.is_none() {
            assert_eq!(result, Ok(true));
        }
    }
}

/// `OP_CHECKLOCKTIMEVERIFY` is enforced, by the rule the legacy checker applies.
#[cfg(feature = "signature-validation")]
#[test]
fn checklocktimeverify_uses_the_callers_lock_time_rule() {
    /// Delegates locktimes to the legacy checker, as a node would.
    struct LockTimes(interpreter::CallbackTransactionSignatureChecker<'static>);

    impl SignatureChecker for LockTimes {
        fn check_signature(
            &self,
            _: &[u8],
            _: &[u8],
            _: &script::Code,
        ) -> Result<bool, interpreter::Error> {
            Ok(false)
        }

        fn check_lock_time(&self, lock_time: i64) -> bool {
            interpreter::SignatureChecker::check_lock_time(&self.0, lock_time)
        }
    }

    let spend_at = |lock_time: i64, is_final: bool| {
        let body = [push(&[50]), vec![0xb1, OP_DROP, OP_1]].concat();
        spend_with(
            &input_script(&[], &body),
            &LockTimes(interpreter::CallbackTransactionSignatureChecker {
                sighash: &|_, _| None,
                lock_time,
                is_final,
            }),
        )
    };
    assert_eq!(spend_at(50, false), Ok(true));
    let unsatisfied = Some(interpreter::Error::UnsatisfiedLockTime);
    assert_eq!(interpreter_error(spend_at(49, false)), unsatisfied);
    // A final input turns the lock time off.
    assert_eq!(interpreter_error(spend_at(50, true)), unsatisfied);
    // A time does not satisfy a height.
    assert_eq!(interpreter_error(spend_at(500_000_000, false)), unsatisfied);
}

/// The check budget, its cap of twenty checks, and the draft ZIP's threshold examples.
#[test]
fn check_budget_and_thresholds() {
    let key1 = key(1);
    let signature = sign(&key1, SIGHASH_ALL);

    // The draft ZIP's worked example: a single-key spend takes an input script of 7,859 bytes,
    // which allows one check.
    let single_key = input_script(core::slice::from_ref(&signature), &single_key_body(&key1));
    assert_eq!(single_key.len(), 7_859);
    assert_eq!(check_budget(single_key.len()).max_checks(), 1);
    assert_eq!(spend_raw(&single_key), Ok(true));

    // One signature checked twice needs two signatures' worth of input script, 15,624 bytes.
    // An argument below the signature pads the input script to the length under test. The
    // signature operation count follows the budget, not the opcodes.
    let copy_body = [
        vec![OP_DUP],
        push(&key1),
        vec![OP_CHECKPQSIGVERIFY],
        push(&key1),
        vec![OP_CHECKPQSIG, OP_NIP],
    ]
    .concat();
    let unpadded = input_script(&[vec![], signature.clone()], &copy_body).len();
    for (input_bytes, expected, count) in [
        (
            2 * SIGNATURE_BYTES - 1,
            Err(interpreter::Error::PqCheckBudget),
            1,
        ),
        (2 * SIGNATURE_BYTES, Ok(true), 2),
    ] {
        // The pad's push prefix takes three bytes, where the empty item's took one.
        let pad = vec![0x55; input_bytes - unpadded - 2];
        let input = input_script(&[pad, signature.clone()], &copy_body);
        assert_eq!(input.len(), input_bytes);
        let result = spend_raw(&input);
        match expected {
            Ok(value) => assert_eq!(result, Ok(value), "{input_bytes} bytes"),
            Err(error) => assert_eq!(
                interpreter_error(result),
                Some(error),
                "{input_bytes} bytes"
            ),
        }
        assert_eq!(
            signature_check_count(&script::Code(copy_body.clone()), check_budget(input_bytes)),
            count
        );
    }

    // The draft ZIP's 2-of-3 body is 128 bytes. Exactly two signers pass, and the spend
    // counts one signature operation for each signature it carries, not for each key. With
    // two signatures the input script is 15,763 bytes.
    let keys: Vec<_> = (1..=3).map(key).collect();
    let body = threshold_body(&keys, 2);
    assert_eq!(body.len(), 128);
    for signers in 0u8..8 {
        let arguments = threshold_arguments(&keys, |index| signers & (1 << index) != 0);
        let input = input_script(&arguments, &body);
        let count = signers.count_ones();
        if count == 2 {
            assert_eq!(input.len(), 15_763);
        }
        assert_eq!(spend_raw(&input), Ok(count == 2), "signers {signers:#05b}");
        assert_eq!(
            signature_check_count(&script::Code(body.clone()), check_budget(input.len())),
            count
        );
    }

    // A 20-of-21 with twenty signatures and one empty item runs twenty checks and passes. A
    // 21-of-21 needs a twenty-first check, which fails before its signature is verified,
    // though the input script carries the bytes to pay for it.
    let keys: Vec<_> = (1..=21).map(key).collect();
    for (required, expected) in [(20, Ok(true)), (21, Err(interpreter::Error::PqCheckBudget))] {
        let body = threshold_body(&keys, required);
        let arguments = threshold_arguments(&keys, |index| index < usize::from(required));
        let input = input_script(&arguments, &body);
        assert!(input.len() / SIGNATURE_BYTES >= usize::from(required));
        let result = spend_raw(&input);
        match expected {
            Ok(value) => assert_eq!(result, Ok(value), "{required}-of-21"),
            Err(error) => assert_eq!(interpreter_error(result), Some(error), "{required}-of-21"),
        }
        assert_eq!(
            signature_check_count(&script::Code(body), check_budget(input.len())),
            MAX_INPUT_CHECKS as u32
        );
    }
}

/// The input script cap of 174,080 bytes, which counts the arguments, the body and their push
/// encodings.
#[test]
fn input_script_size_boundary() {
    assert_eq!(MAX_INPUT_SCRIPT_BYTES, 174_080);
    // As many signature-sized arguments as fit, then a filler argument that brings the input
    // script to the length under test. The body drops them all.
    let full = MAX_INPUT_SCRIPT_BYTES / push(&[0; MAX_ARGUMENT_BYTES]).len();
    assert_eq!(full, 22);
    let mut body = vec![OP_2DROP; (full + 1) / 2];
    body.extend(vec![OP_DROP; (full + 1) % 2]);
    body.push(OP_1);
    let fixed = input_script(&vec![vec![7; MAX_ARGUMENT_BYTES]; full], &body).len();
    for (input_bytes, expected) in [
        (MAX_INPUT_SCRIPT_BYTES - 1, Ok(true)),
        (MAX_INPUT_SCRIPT_BYTES, Ok(true)),
        (MAX_INPUT_SCRIPT_BYTES + 1, Err(Error::InputSize)),
    ] {
        // The filler's push prefix takes three bytes.
        let mut arguments = vec![vec![7; MAX_ARGUMENT_BYTES]; full];
        arguments.push(vec![7; input_bytes - fixed - 3]);
        let input = input_script(&arguments, &body);
        assert_eq!(input.len(), input_bytes);
        assert_eq!(spend_raw(&input), expected, "{input_bytes} bytes");
    }
}
