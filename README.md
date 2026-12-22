# Verify the Sparse Post-Quantum Ratchet (SPQR) using Lean

A project to formally verify [SparsePostQuantumRatchet](https://github.com/signalapp/SparsePostQuantumRatchet),
a Rust implementation of Signal's post-quantum secure ratchet protocol.

The verification uses [Lean 4](https://lean-lang.org) and relies on the Lean representation
of the Rust code produced by [Aeneas](https://github.com/AeneasVerif/aeneas).

Maintained by [The Beneficial AI Foundation](https://www.beneficialaifoundation.org/).

## Repository Structure

| Path | Contents |
|---|---|
| [`src/`](./src/) | Rust source of the SPQR crate, identical to the pinned upstream commit (`aeneas-config.yml`). |
| [`translation-patches/`](./translation-patches/) | Rust changes needed for the translation, one function per patch, applied only while extracting (see [`scripts/README.md`](./scripts/README.md)). |
| [`SrcTranslated/`](./SrcTranslated/) | Aeneas-auto-generated Lean files (`Types.lean`, `Funs.lean`, never edited by hand) plus hand-written externals (`TypesExternal.lean`, `FunsExternal.lean`). |
| [`Spqr/Math/`](./Spqr/Math/) | Project-wide mathematical infrastructure, implemented in Lean. |
| [`Spqr/Specs/`](./Spqr/Specs/) | Lean spec theorem files: specs of individual Rust functions, organised to mirror the Rust module tree, and in `Braid/`, specs of ML-KEM Braid properties over runs of the state machine, organised by the Braid spec's sections. |
| [`aeneas-config.yml`](./aeneas-config.yml) | Aeneas extraction configuration. |
| [`scripts/`](./scripts/) | Project tooling scripts (extraction, diffing, linting, auditing). |
| [`doc/`](./doc/) | Style and workflow/PR guides. |

## Public API verification

[`Challenge.lean`](./Challenge.lean) lists the Lean correctness statements for `empty_state`,
`initial_state` (V0 and V1), `current_version`, `send`, and `recv`, including their hypotheses.
[`PublicApiProofs.lean`](./PublicApiProofs.lean) exposes the existing proofs from `Spqr/Specs/Lib/`.

On Linux with [Bubblewrap](https://github.com/containers/bubblewrap) available, run `lake build`
to prepare the dependencies, then run the same command as Lean CI.

```bash
PATH="$(lean --print-prefix)/bin:$PATH" lake comparator
```

Comparator checks the six theorem statements and their transitive axiom dependencies. Both Lean's
kernel and the independent Nanoda kernel bundled with Lean recheck the proofs. The `sorry` stubs in
the challenge mark the statements to compare. `comparator.json` excludes `sorryAx` from the permitted
proof dependencies.

The [allowlist](./comparator.json) permits Lean's `propext`, `Classical.choice`, and `Quot.sound`,
along with the following project axioms.

- `spqr.decode_state_pb_total` and `spqr.encode_state_pb_roundtrip` cover protobuf decoding
  totality and the round trip after successful encoding.
- `spqr.kdf.hkdf_to_slice_spec` specifies the external HKDF implementation.
- `libcrux_hmac.hmac_sha256_tag32_spec` specifies the external HMAC tag length.
- `alloc.fmt.format_spec` assumes that formatting error messages succeeds.

When changing a public contract, review the statement in `Challenge.lean` together with its proof
and the model definitions it uses. Update `comparator.json` when adding or removing a checked claim,
and review any change to the axiom allowlist explicitly.

## Contributing

See [`CONTRIBUTING.md`](./CONTRIBUTING.md).

## Code of Conduct

We follow the [Rust Code of Conduct](https://www.rust-lang.org/policies/code-of-conduct),
with the following additional clause:

- We respect the rights to privacy and anonymity for contributors and people in
  the community. If someone wishes to contribute under a pseudonym different to
  their primary identity, that wish is to be respected by all contributors.

## License

This repository is dual-licensed:

- **Upstream source** is licensed under
  [AGPL-3.0-only](./LICENSE), inherited from
  [signalapp/SparsePostQuantumRatchet](https://github.com/signalapp/SparsePostQuantumRatchet).
  The [Aeneas](https://github.com/AeneasVerif/aeneas)-generated Lean translation
  in `Types.lean` and `Funs.lean` in [`SrcTranslated/`](./SrcTranslated/) is a derivative of that source
  and is therefore also covered by [AGPL-3.0-only](./LICENSE).

- **Other contributions** (such as hand-written Lean code under
  [`Spqr/Math/`](./Spqr/Math/) or [`Spqr/Specs/`](./Spqr/Specs/)) are
  released under the [Apache License, Version 2.0](./LICENSE-APACHE).
