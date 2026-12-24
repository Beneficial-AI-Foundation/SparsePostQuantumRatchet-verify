# SPQR correctness properties

This document lists the correctness properties of the SPQR implementation
(`src/`), each grounded in the ML-KEM Braid specification, the SCKA paper, or
the code itself, together with its verification status in Lean.

References:

- **Spec**: R. Schmidt, *The ML-KEM Braid Protocol*, Rev. 1, last updated
  2025-09-26 (`mlkembraid.pdf`). Section numbers below refer to it.
- **SCKA**: Auerbach, Dodis, Jost, Katsumata, Schmidt, *How to Compare
  Bandwidth Constrained Two-Party Secure Messaging Protocols* (`2025-2267.pdf`).
  Def. 3.1 and Fig. 1 give the formal SCKA interface and correctness game the
  spec defers to in §1.1.
- **Code**: `src/` at `dd8e6b9`, which carries Signal SPQR v1.6.0 (upstream `06959b4`).
  Line numbers refer to that commit. Until 2026-10-15 the catalog cited `d47083c`.
- **Lean**: `Spqr/` on `main`. Aeneas output is in `SrcTranslated/`. Line numbers in
  `Spqr/` and `SrcTranslated/` refer to `main` at `d6464b8` (2026-12-23).

Status values:

| Status | Meaning |
|--------|---------|
| Proved | Theorem on `main`, no `sorry`, and no hand-written axiom beyond the five §1 documents: `hkdf_to_slice_spec`, `encode_state_pb_roundtrip`, `decode_state_pb_total`, `libcrux_hmac.hmac_sha256_tag32_spec` and `alloc.fmt.format_spec`. (`KeyPairCompressedBytes.from_seed_spec` is a theorem since #661, and `potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275_spec` since #802. `encode_state_pb_spec` is a theorem since #857; its earlier unconditional axiom was inconsistent, #851.) Closures can also contain the Aeneas library's `core.fmt.Formatter` axiom and `native_decide` artifacts of extracted definitions, and `bv_decide` artifacts (ruling S-16, extended 2026-10-15). §1 carries each one's location, postcondition and whether it is avoidable; this cell names them only so that a `Proved` row can be checked against its own definition |
| Proved (branch) | Theorem exists only on a property branch, not on `main`, usually with an open draft PR. A property branch adds no axiom; its row says what its closure contains. The proofs of the closed draft PR #46 (`la/lean-v1-protocol-proofs`) do not count: they used liveness axioms, two of them false as stated. |
| Open | Statement fixed, no theorem yet |
| Axiom | Cannot be a theorem: the code calls an opaque library function |

One case needs saying, because `Open` as defined above assumes the statement is
settled. An `Open` row that also carries a `Finding:` annotation has a statement
that is **known wrong** and is being restated in a named later phase, so `Open`
there means "no theorem *and* no settled statement". states-pb-roundtrip is the row this
covers. No new status value is introduced: the §12 index vocabulary is unchanged,
and a `Domain:` or `Finding:` line never changes a row's status by itself.

Rows are keyed by name. The old numeric IDs (`PROP-n` and the requirement-style IDs)
are retired and are not reused.

---

## 1. Verification setup

Aeneas extracts the whole crate (`aeneas-config.yml` has no `start_from`),
including `lib.rs` `initial_state`, `send`, `recv`. The extracted code is `src/`
with the 26 patches in `translation-patches/` applied (each states why and claims
identical behaviour, apart from logging), and without the items listed under
`[package.metadata.charon] exclude` in `Cargo.toml` (`gf::accelerated`,
`gf::check_accelerated`, `log`, some prost-derived impls). The patches'
"identical behaviour" claims are reviewed, not proved, and belong to the trusted
base. Specs are written in
weakest-precondition style over the `Result` monad:
`f args ⦃ r => P r ⦄` means `f args` succeeds and its value satisfies `P`.

Opaque items and how they are handled:

| Item | Handling |
|------|----------|
| `kdf::hkdf_to_slice` | Lean `noncomputable opaque` (`SrcTranslated/FunsExternal.lean:2498`); behaviour given by `axiom hkdf_to_slice_spec` (`Spqr/Specs/Kdf/HkdfToSlice.lean:29`) in terms of an RFC 5869 model with `opaque HMAC_SHA256`. One of three hand-written axioms under `Spqr/` (the other two are in the prost row below). |
| `incremental_mlkem768::potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275` | Extracted since #802 (`SrcTranslated/Funs.lean:9439`), no longer an opaque stub. Its hax contract is the theorem `potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275_spec` (a 2080-byte state gives a result of length 2080, if any), and `..._stateOut` shows that it returns `None` on every state that the FIPS 203 model of `encapsulate1` writes (`Spqr/Specs/IncrementalMlkem768/PotentiallyFixState.lean`). The hand-written contract axiom is deleted. |
| `PolyDecoder::decoded_message` | Extracted (`SrcTranslated/Funs.lean:8823`) from a patched body (`translation-patches/polynomial-PolyDecoder-decoded_message.patch`). Specified since #683 (`Spqr/Specs/Encoding/Polynomial/PolyDecoder/DecodedMessage/`), with `binary_search` specified for points (`binary_search_Pt_spec`). |
| libcrux ML-KEM: `from_seed`, `pk1`, `pk2`, `sk`, `validate_pk_bytes`, `encapsulate1/2`, `decapsulate_compressed_key` | Concrete `def`s since #661 (2026-10-20), not stubs: FIPS 203 models in `SrcTranslated/FunsExternal.lean:1606-2045`, each with a proved spec theorem, over the record `Fips203.stdPrimitives` (`Spqr/Crypto/Fips203/Primitives.lean:72`). `stdPrimitives` is an `opaque` constant for the FIPS 202 hash functions, not an axiom: no theorem can depend on what SHA-3 or SHAKE compute. Built against libcrux-ml-kem 0.0.10. |
| libcrux `hmac` | Opaque stub (`noncomputable opaque` at `SrcTranslated/FunsExternal.lean:1548`), not an axiom. Built against libcrux-hmac 0.0.8. |
| libcrux size functions `Ciphertext1::len`, `Ciphertext2::len`, `pk2_len` | Hand-written `def`s since #816 (`SrcTranslated/FunsExternal.lean:1632`, `:1649`, `:1682`), with the libcrux-ml-kem 0.0.10 bodies: the two ciphertext lengths return their length parameter, and `pk2_len` returns 1152. Each has a step spec. They are models, checked against the libcrux source by reading, not extracted. `pk1_len`, `encaps_state_len` and `SHARED_SECRET_SIZE` were already `def`s. The former premise `MlkemSizes` is gone. |
| `libcrux_hmac.hmac_sha256_tag32_spec` | **Hand-written** `@[step] axiom` at `SrcTranslated/FunsExternal.lean:1595`, not an aeneas signature stub: it carries a postcondition, namely that the returned tag is 32 bytes (`⦃ (r : alloc.vec.Vec U8) => r.length = 32 ⦄`). **Unavoidable**: `libcrux_hmac.hmac` is itself opaque, so there is nothing to prove the postcondition from. Specialised to `.Sha256` with `some 32#usize`, the only shapes the crate calls, so it adds no surplus assumption. Not unsound. It is in the axiom closure of `mac_hdr_spec` and `mac_ct_spec`, which carry the **Proved** status of mac-inputs. |
| `KeyPairCompressedBytes.from_seed_spec` | A theorem since #661 (`SrcTranslated/FunsExternal.lean:1761`), no longer an axiom. Removed from the allowlist 2026-10-27. |
| prost `Message` impls for `PqRatchetState` | Not reached by any proof. `lib.rs` routes all state encoding and decoding through `encode_state_pb` / `decode_state_pb` (patch `lib-state_pb.patch`; `noncomputable opaque` at `SrcTranslated/FunsExternal.lean:2541,2546`). **Hand-written** axioms `encode_state_pb_roundtrip` (`Spqr/Specs/Lib/StatePb.lean:41`: every successful encoding decodes back to the encoded state) and `decode_state_pb_total` (`:55`: decoding never panics). **Unavoidable** while prost is opaque. Until #857 the first axiom was `encode_state_pb_spec`, which also claimed that encoding always succeeds. #851 derived `False` from it. `encode_state_pb_spec` is now a theorem with the premise `EncodeReturns` (encoding returns), and the specs of `initial_state`, `send` and `recv` assume `EncodeReturns` for the record they encode. That prost's encode/decode round-trips `PqRatchetState` is assumed, not checked here. Admitted to the gate-4 allowlist 2026-10-15 (user decision; block "Trusted base added on main, admitted 2026-10-15"). |
| `alloc::fmt::format` | **Hand-written** `@[step] axiom alloc.fmt.format_spec` at `SrcTranslated/FunsExternal.lean:1146`: formatting succeeds, the string is unspecified. Needed because upstream v1.6.0 builds error strings with `format!` (`src/v1/chunked/states/serialize.rs:116`, `src/lib.rs:183`, both formatting a `u8`). Avoidable only by modelling `alloc.fmt.format`. In the closure of `Message.deserialize_spec` (message-wire-format). Admitted to the gate-4 allowlist 2026-10-15 (user decision; block "Trusted base added on main, admitted 2026-10-15"). |

Hand-written `sorry`s on `main`: none (at `d6464b8`, `grep -rn sorry Spqr SrcTranslated`
matches only docstrings in `Spqr/Crypto/Fips203/`). The map-iterator `next := sorry` instance (aeneas#1043) is gone since
the re-extraction (#658). Closures can also contain `bv_decide` artifacts
(`spqr.util.inz_spec._native.bv_decide.ax_1_13`, in `inz_spec` and through it
`verify_hdr_spec` / `verify_ct_spec`). These are covered by ruling S-16 as extended
2026-10-15 to `._native.bv_decide.ax_*` artifacts (user decision).

Since #860, CI checks six public API theorems (`empty_state_spec`, `initial_state_spec_v0`,
`initial_state_spec_v1`, `current_version_spec`, `send_spec`, `recv_spec`) with Lean Comparator
against the statements in `Challenge.lean`, with both the Lean kernel and the Nanoda kernel. Its
allowlist (`comparator.json`) is Lean's three axioms and the five hand-written axioms above.

Layers, from the spec's point of view:

1. **SCKA interface** (§1.1): the properties any SCKA must satisfy.
2. **ML-KEM Braid** (§1.2–§2.6): `src/v1/`, `src/authenticator.rs`,
   `src/incremental_mlkem768.rs`, `src/encoding/`.
3. **Chain and API** (`src/chain.rs`, `src/lib.rs`): the SCKA-to-secure-messaging
   compiler of SCKA §3 / Fig. 2. Outside the spec; properties there are
   grounded in the code only.

How the layers relate to the SCKA paper: ML-KEM Braid is the concrete form of
Opp-UniKEM-CKA (SCKA §4.1, Fig. 16), with the paper's offline/online
encapsulation split into `encaps1` (needs only the header) and `encaps2` (needs
the full key), which is what produces the 11 states. The internal
authenticator (§2.4) has no counterpart in Fig. 16, which relies on the outer
AEAD. In the Fig. 2 compiler, `chain.add_epoch` is the key mix-in,
`chain.send_key`/`recv_key` are the per-epoch sending and receiving chains, and
`ChainParams { max_jump: 25_000, max_ooo_keys: 2_000 }` (`chain.rs:35`) are
its tuning constants.

Provenance (PROV-01). Every property row below carries a `Source:` field, and
every citation in that field must resolve. There are exactly three forms:

- `Source: Spec §x.y` — a section of the ML-KEM Braid document above. Resolved
  against `docs/spec-sections.txt`, which lists every section number of the
  document, transcribed from its table of contents.
- `Source: SCKA Def. n` / `Source: SCKA Fig. n` — a numbered definition or
  figure of the SCKA paper. Resolved against `docs/scka-refs.txt`, transcribed
  the same way.
- `Source: src/path.rs:a-b` — the code at `dd8e6b9`. Resolved by checking that
  the file exists and that lines `a..b` are within it.

A row with more than one ground cites each, semicolon-separated. **Every**
listed citation must resolve: one good citation does not rescue a broken one
beside it. Anything outside the three forms — a `Spqr/Specs/**` lemma, a
planning document — belongs on a separate `Evidence:` line, which is recorded
but not gated. The ML-KEM Braid document's own figures have no citation form of
their own; cite the section that contains the figure.

Gate 5 (`scripts/check-provenance.py`, run by `scripts/check-gates.sh`)
resolves every citation of every row and cross-checks the row IDs against the
§12 index. A row whose provenance cannot be established is marked
`Source: Unsourced - <why>`, which fails the gate deliberately: an unresolvable
row is a finding, not a pass.

---

## 2. SCKA interface (§1.1)

The spec lists five informal properties. SCKA Def. 3.1 gives their formal
shape: `Send → ((t, K), ρ, t_snd)`, `Receive(ρ) → ((t, K), t_rcv)`, where
`(t, K)` is an optional epoch/key pair. In the code the v1 layer returns the
optional key as `EpochSecret { epoch, secret }` and never returns `t_snd` or
`t_rcv`; both are computed in `lib.rs` as `msg.epoch - 1`
(`lib.rs:299`, `lib.rs:462`). On the receive side, `msg` is the preamble that
`msg_preamble` parses (`lib.rs:563-590`). One exception: when the peer's version
byte is above ours, `recv` does not run the v1 machine and returns the chain key of
epoch 0 at the message's index (`lib.rs:383-420`).

### session-key-agreement: Session key consistency

If both parties output `(t, K)` and `(t, K')`, then `K = K'`.

Source: Spec §1.1; SCKA Def. 3.1

Reduces to: both parties' `EpochSecret.secret` for epoch `t` equal
`KDF_OK(ss, t)` for the same ML-KEM shared secret `ss`, which needs kem-correctness
(KEM roundtrip) and kdf-ok-sites (both KDF_OK sites identical). Status: **Open**.
kem-correctness is proved (#844), but only under the K-PKE noise bound. So a
deterministic statement carries that bound as a premise for each epoch's key pair and
message. A statement without the premise is probabilistic: the parties disagree with
probability at most `q · ε`, which needs the SCKA correctness game of the SCKA paper
(Def. 3.1, App. B.1) and a model of the code's randomness.

### epoch-uniqueness: Per-participant epoch uniqueness

Obligations: `send-epochs-unique`, `epochs-unique`

Each party outputs at most one key per epoch.

Source: Spec §1.1; SCKA Fig. 1; src/v1/chunked/states.rs:203-220; src/v1/chunked/states.rs:361-369

Structural part: exactly two arms of the state machine return a key,
`HeaderReceived.send` (spec transition 7, `states.rs:203-220`) and
`EkSentCt1Received.recv` on a completing `Ct2` chunk (transition 5,
`states.rs:361-369`). All other `send` arms and all other `recv` arms return
`key = None`. Trace part: over any run of successful `send`/`recv` calls by one
party, from any starting state, no two emitted keys carry the same epoch (SCKA
Fig. 1, `Send-P` line 14 and `Receive-P` line 7; App. B.1 "Unique epochs"). The
keys come out at consecutive epochs: `HeaderReceived@e` emits `e` and moves to
`Ct1Sampled@e`, whose next key can only be at `e + 1`, and `EkSentCt1Received@e`
emits `e` and moves to `NoHeaderReceived@(e + 1)`.

Theorem: epoch-uniqueness is `spqr.v1.chunked.states.epochs_nodup`, in
`Spqr/Specs/Braid/Scka/EpochUniqueness.lean`. The Lean names and docstrings do not
carry the ID; this row is the mapping.

Status: **Proved** (#574, on `main`) in `Spqr/Specs/Braid/Scka/EpochUniqueness.lean`. The structural part is
`send_key_epoch` and `recv_key_epoch` (only these arms can emit) with their converses
`send_HeaderReceived_key_isSome` and `recv_EkSentCt1Received_key_isSome` (those arms always
emit when they succeed); the trace part is `epochs_nodup`, via
`epochs_consecutive` (keys at `keyFloor s, keyFloor s + 1, …`) and
`epochs_strictly_increase`. No theorem depends on `sorryAx`: since the re-extraction at
`dd8e6b9` the closures contain only the Lean core axioms, the Aeneas `core.fmt.Formatter`
axiom and `native_decide` artifacts of extracted definitions. Scope: the crate with overflow checks, or a release run in which no call
overflows (Spec §3.8); `States`, not the public API. Statement ACCEPT:
`docs/statement-reviews/epochs-unique-3.md` (round 3; round 2 also ACCEPT).

What is not claimed: a run that restarts from an older saved state. Uniqueness is false
there. From one saved state `s`, two continuations that both emit a key emit it at the same
epoch, `keyFloor s` (`epochs_consecutive`). From `HeaderReceived(e)` the second secret comes
from fresh randomness (`encaps1`, `src/v1/unchunked/send_ct.rs:129`), so one epoch gets two
different secrets. A caller must persist each new state and must never return to an older
one. Neither the crate nor ML-KEM Braid states this. The effects and the Signal analysis are
in `docs/sec-01-wire-malleability.md`, section "State rollback".

### api-epochs-consecutive: Epochs over the public API

epoch-uniqueness is about `States`. The public API decodes the state from bytes, runs one
step and encodes the state again on every call (`spqr::send`, `src/lib.rs:264-325`, and
`spqr::recv`, `src/lib.rs:355-486`). This row lifts the epoch result to that API.

Take any sequence of successful `spqr::send` and `spqr::recv` calls by one party, in which
each call's input state is the state bytes that the previous call returned. Then the epoch
secrets that the calls pass to `Chain::add_epoch` carry consecutive epochs. So the
`assert!` in `add_epoch` (`src/chain.rs:356-375`) never fails.

The proof needs three support results:

1. If `States::from_pb` succeeds on the output of `States::into_pb`, it gives the same
   variant and the same inner epoch. So `keyFloor` survives the save. For reachable states
   the full round trip is now proved (reachable-states-pb-valid, #846).
2. The prost codec gives back the encoded state. This is `encode_state_pb_spec`, a theorem
   from the axiom `encode_state_pb_roundtrip` since #857, under the premise `EncodeReturns`
   that the encoding returns.
3. Version negotiation ends before the first key. The `Ordering::Less` arm of `recv` resets
   the state to `init_a` or `init_b` (`src/lib.rs:422-445`). A v1 `recv` clears
   `version_negotiation`, and every key comes after a v1 `recv`. This invariant is not proved.

What is not claimed: a run that restarts from an older saved state (see the note on
epoch-uniqueness), and the message keys (message-keys-unique).

`spqr::send` and `spqr::recv` have specs that CI checks with Lean Comparator (`send_spec`, #853;
`recv_spec`, #821; §1). `send_spec` assumes that the decoded inner state satisfies `ShapeInv`
and that the chain conditions of `SendAssumptions` hold. Deriving these along a run is issue
#843.

Status: **Open**. No statement yet. Needs epoch-uniqueness and chain-epoch-sync.

Source: SCKA Fig. 1; src/lib.rs:264-325; src/lib.rs:355-486; src/v1/chunked/states/serialize.rs:10-90; src/chain.rs:356-375

### epoch-agreement: Epoch agreement

`t_snd` returned by `Send` equals `t_rcv` returned by the matching `Receive`.

Source: Spec §1.1; src/lib.rs:299; src/lib.rs:462

In the code both equal `msg.epoch - 1`, so the property holds by
construction once the wire epoch is the sender's state epoch:
for every `States` variant, `send` puts `state.epoch()` in `msg.epoch`
(`states.rs:120-271`), and no `send` arm changes the epoch.
This covers the equal-version path. When the peer's version is above ours, `recv`
returns the epoch-0 chain key (`lib.rs:383-420`) and no `t_rcv` is computed from
`msg.epoch`.
Status: **Open**; statement drafted (`docs/statements/epoch-agreement.md`, Lean block SHA
`bbdce0c5`), not yet reviewed. Note that the spec's own pseudocode computes `t_rcv` as
`state.epoch - 1` of the receiver, which differs from `t_snd` for delayed
messages; the code's choice is the one that satisfies the property. Recorded as D7
(`receiving-epoch-from-message`, §11).

### epoch-knowledge: Sender and receiver epoch knowledge

When `Send` returns `t_snd` (resp. `Receive` returns `t_rcv`), the caller has
emitted keys for epochs `1 … t`, and its chain holds a link for every epoch from `0` to `t`. Epoch
0 has no SCKA key: its link comes from the initial key, through `Chain::new`.

Source: Spec §1.1; SCKA Fig. 1; SCKA Fig. 2; src/lib.rs:297; src/lib.rs:465; src/chain.rs:333-375

With `t_snd = msg.epoch - 1` this says: a party at state epoch `e` has emitted
keys for epochs `1..e-1`. Trace property over the v1 machine plus the chain
(`chain.add_epoch` is called with every emitted key, `lib.rs:297,465`).
Status: **Open**; statement drafted (`docs/statements/epoch-knowledge.md`). Review round 1 (2026-11-02): HUMAN_RULING on epoch 0, `docs/statement-reviews/epoch-knowledge-1.md`. Ruled 2026-11-02 (user): epoch 0 has no SCKA key, as in the SCKA paper's Fig. 1; the chain holds epoch 0 from `Chain::new`, as in its Fig. 2 and `src/chain.rs:333-354`. Restated; ACCEPT 2026-11-02, round 2, `docs/statement-reviews/epoch-knowledge-2.md` (statement SHA `893c3db8`).
The statement is over `States` and `Chain`, not the public API: the epoch a `send` or `recv`
reports, `msg.epoch - 1`, is covered by the keys the run emitted, and a chain fed those keys
reaches it, which is the precondition of `chain.send_key` / `recv_key` (`lib.rs:299`,
`lib.rs:467`). Needs epoch-uniqueness (proved: `emitted_epochs_below_keyFloor` gives the
emitted epochs), add-epoch (proved) and chain-epoch-sync (drafted). It does not need
transition-refinement. Lifting it to the API is api-epochs-consecutive's job.

---

## 3. Incremental KEM (§1.2)

Code interface (`incremental_mlkem768.rs`): `generate(rng) → Keys { hdr, ek, dk }`
with `hdr` (64 bytes) and `ek` (1152 bytes) built inside libcrux;
`encaps1(hdr, rng) → (ct1, es, ss)` (960, 2080, 32 bytes);
`encaps2(ek, es) → ct2` (128 bytes); `decaps(dk, ct1, ct2) → ss`;
`ek_matches_header(ek, hdr) = validate_pk_bytes(hdr, ek).is_ok()` (`:28-30`).
The crate never computes SHA3 itself.

### kem-correctness: KEM roundtrip

Obligations: `kem-generate`, `kem-roundtrip`

For `Keys { hdr, ek, dk } = generate(r)`, `(ct1, es, ss) = encaps1(hdr, r')`,
`ct2 = encaps2(ek, es)`: `decaps(dk, ct1, ct2) = ss`.

Source: Spec §1.2; src/incremental_mlkem768.rs:34-171

The three key components must be bound to one `generate` call; an axiom
quantifying over independent `hdr`, `ek`, `dk` is too strong.

Status: **Proved** (#844, on `main` as `ac7fb30`, closes #789) as
`decaps_encaps_roundTrip` (`Spqr/Specs/Braid/IncrementalKem/KemRoundTrip.lean`). One party
runs `generate`, the other runs `encaps1` on its header and `encaps2` on its `ek` and the
`encaps1` state, each with its own generator. If `fill_bytes`, `generate`, `encaps1` and
`encaps2` succeed and the K-PKE noise bound holds at the seed and the message read from the two
`fill_bytes` buffers, then `decaps keys.dk ct1 ct2` returns the `encaps1` secret. The proof
composes `generate_spec`, `encaps1_spec`, `encaps2_spec` and `decaps_spec`
(`Spqr/Specs/IncrementalMlkem768/`) with `Fips203.Refinement.ssBytes_roundTrip`
(`Spqr/Crypto/Fips203/Refinement/LibcruxDecaps.lean:97`, #661) and with
`encaps2EffectiveState_stateOut` (#802: the libcrux 1275 workaround does not change the state
that `encapsulate1` writes). Review: ACCEPT 2026-12-07, round 3,
`docs/statement-reviews/kem-roundtrip-3.md` (statement SHA `7870319a`).

The result is about the FIPS 203 models of the libcrux functions, not about libcrux. The noise
bound stays a premise. Without it the claim is not provable, because the hash functions are
opaque, and for the real SHA-3 and SHAKE it almost certainly has counterexamples (ML-KEM-768
fails with probability about 2^-164.8 for each input, over 2^768 inputs). The probability that
the premise fails is a separate, probabilistic statement, and it is not bounded here.
`generate_spec`
(`Spqr/Specs/IncrementalMlkem768/Generate.lean`) is **Proved**: `ek` and `hdr` are the
corresponding slices of `dk`, with the sizes above.

### kem-header-binding: Header binding

`ek_matches_header(ek, hdr)` holds iff `hdr` is the header libcrux derives
from the key pair whose vector part is `ek` (§1.2.1: `hdr = ek_seed ‖
SHA3-256(ek)` for the FIPS 203 encoding of `ek`).

Source: Spec §1.2.1; src/incremental_mlkem768.rs:28-30

The spec writes the hash as `SHA3-256(ek_seed ‖ ek_vector)`; the code hashes the FIPS 203
encoding `ek_vector ‖ ek_seed` and also checks lengths and the encoding. Recorded as D8
(`ek-check-fips-order`, §11).

Status: **Open, no longer an axiom** (2026-11-02). Since #661 `validate_pk_bytes` is a
concrete model (`SrcTranslated/FunsExternal.lean:1892`): it accepts iff `hdr` has 64 bytes,
`ek` has 1152 bytes, `hdr[32..64] = H(ek ‖ hdr[0..32])`, and `ek` passes the FIPS 203
modulus check. The forward half (a key pair from `generate` passes) follows from
`pk1HashValid_pk1Bytes` and `pk2Valid_pk2Bytes`
(`Spqr/Crypto/Fips203/Refinement/EncapsBytes.lean:365-428`), `generate_spec` and
`ek_matches_header_spec`. The converse as worded ("`hdr` is libcrux's header for the key
pair") is stronger than what the check tests: it accepts any seed half with a matching
hash and any `ek` that passes the modulus check, whether or not some key pair has it. The
row needs restating against the two checks before a statement review. The model follows
libcrux-ml-kem 0.0.7 (`src/ind_cca/incremental.rs:297-339`); whether 0.0.10 differs is not
checked. The exact byte string hashed must be taken from libcrux, not from the spec prose
"`ek_seed || ek_vector`": FIPS 203 places the seed last in the encoded key.

---

## 4. Erasure code and field arithmetic (§1.3, §2.2 Encode/Decode, §3.6)

### point-roundtrip: Point roundtrip

`Pt.deserialize(Pt.serialize(p)) = ok p`. **Proved**
(`Spqr/Specs/Encoding/Polynomial/Pt/{Serialize,Deserialize}.lean`).

Source: src/encoding/polynomial.rs:30-48
Evidence: Spqr/Specs/Encoding/Polynomial/Pt/{Serialize,Deserialize}.lean

### erasure-decode-any-n: Decode from any N chunks

If a message fits in `N` codewords, `PolyDecoder` reconstructs it from any
`N` distinct codewords (§3.6).

Status: **Proved** for SPQR's four message lengths (#845, on `main` as `2afea05`, closes #791),
in `Spqr/Specs/Encoding/Polynomial/PolyDecoder/DecodeAnyN.lean`. Let the message have 96, 960,
1152 or 160 bytes, and let every chunk come from `next_chunk` on the encoder that `encode_bytes`
returns for it. The chunks can arrive in any order and repeat. A decoder from `new`, fed the
chunks with `add_chunk`, returns the message from `decoded_message` once the chunks carry at
least `L / 32` distinct indices (`decoded_message_of_enough_indices`), and returns `None` while
they carry fewer (`decoded_message_none_of_few_indices`). The proof works on the extracted
`new`, `add_chunk`, `decoded_message`, `encode_bytes` and `next_chunk`. The closures contain
only Lean's three axioms. Review: ACCEPT 2026-12-07, round 2,
`docs/statement-reviews/erasure-decode-any-n-2.md` (statement SHA `43dcbe6f`).

What is not claimed: other message lengths, and chunks that do not come from the honest
encoder. That consecutive chunks carry distinct indices is #817: `nextChunks_index_ne` shows
that two `next_chunk` calls fewer than 2^16 apart emit different indices
(`Spqr/Specs/Encoding/Polynomial/PolyEncoder/NextChunk.lean`).

Source: Spec §3.6; src/encoding/polynomial.rs:918-976
Evidence: Spqr/Specs/Encoding/Polynomial/PolyDecoder/DecodeAnyN.lean; Spqr/Specs/Encoding/{Encoder,Decoder,Polynomial}/

### gf16-field-agreement: GF(2^16) arithmetic

`GF16` add, sub, eq, mul, div and their assign forms agree with
`GaloisField 2 16` (`Spqr/Math/Gf16/Field.lean:36`). **Proved**
(`Spqr/Specs/Encoding/Gf/`, no `sorry`). `mul2_u16` and `mul_assign` are extracted
with their SIMD branches removed (`translation-patches/gf-mul2_u16.patch`,
`gf-MulAssign_ref-mul_assign.patch`); `mul2_u16_spec_poly` specifies the portable
path. Upstream `div_impl` now calls `mul2_u16` (`gf.rs:548-557`). The accelerated
code (`gf::accelerated`) is excluded from extraction and unverified.

Source: Spec §2.2; src/encoding/gf.rs:16-196; src/encoding/gf.rs:216-225; src/encoding/gf.rs:548-557
Evidence: Spqr/Math/Gf16/Field.lean:36; Spqr/Specs/Encoding/Gf/

---

## 5. Parameters (§2.2)

### kem-constants: KEM constants

`HEADER_SIZE = 64`, `EK_SIZE = 1152`, `CT1_SIZE = 960`, `CT2_SIZE = 128` for
ML-KEM-768. Code: `HEADER_SIZE = pk1_len()`, `ENCAPSULATION_KEY_SIZE = pk2_len()`
(`incremental_mlkem768.rs:13,15`), `ensures` clauses 960/2080/32/128 on
`encaps1`/`encaps2`. Status: **Proved** (support row, Evaluation band). `HEADER_SIZE_spec`
(`Spqr/Specs/IncrementalMlkem768/HEADER_SIZE.lean`) gives `HEADER_SIZE = 64`, and
`encaps1_spec` and `encaps2_spec` give the output sizes 960, 2080 (`encapsStateSize`), 32
(`sharedSecretSize`) and 128. Since #816 (`4fb4bfb`), `pk2_len`, `Ciphertext1::len` and
`Ciphertext2::len` are hand-written models of libcrux-ml-kem 0.0.10 (§1), and
`ENCAPSULATION_KEY_SIZE`, `CIPHERTEXT1_SIZE` and `CIPHERTEXT2_SIZE` have step specs and `_eq`
lemmas giving 1152, 960 and 128 (`Spqr/Specs/IncrementalMlkem768/`). The three values rest on
those models, not on extracted code. braid-machine-refinement no longer takes them as the
premise `MlkemSizes`.

Source: Spec §2.2; src/incremental_mlkem768.rs:8-15

### kdf-ok-sites: KDF_OK

Both derivation sites, `HeaderReceived::send_ct1` (`unchunked/send_ct.rs:129-135`)
and `EkSentCt1Received::recv_ct2` (`unchunked/send_ek.rs:150-158`), call
`hkdf_to_vec(salt = [0u8; 32], ikm = ss, info = "Signal_PQCKA_V1_MLKEM768:SCKA Key" ‖ epoch_be, 32)`.
This is the spec recipe (salt = zero block of hash length, IKM = shared
secret, info = `PROTOCOL_INFO ‖ ":SCKA Key" ‖ ToBytes(epoch)`, length 32).
Status: **Open**; `hkdf_to_vec_spec` (**Proved**) gives the HKDF value.

Source: Spec §2.2; src/v1/unchunked/send_ct.rs:129-135; src/v1/unchunked/send_ek.rs:150-158

### kdf-auth-inputs: KDF_AUTH info and length

Decided behaviour (D1): `Authenticator::update(ep, k)`, on an authenticator whose
`root_key ‖ k` fits in memory, calls HKDF-SHA256 with `salt = [0u8; 32]`,
`ikm = root_key ‖ k`,
`info = "Signal_PQCKA_V1_MLKEM768:Authenticator Update" ‖ ep_be` and length 64,
and sets `root_key = out[..32]`, `mac_key = out[32..]`, each 32 bytes
(`authenticator.rs:43-54`).

Info and length are the spec's: §2.2 defines
`KDF_AUTH(root_key, update_key, epoch)` with
`info = PROTOCOL_INFO ‖ ":Authenticator Update" ‖ ToBytes(epoch)` and length 64.
Salt and IKM are not. The spec sets `salt = root_key` and `ikm = update_key`; the
code passes a zero salt and concatenates the two into the IKM. The statement above
asserts the **code**, per the provisional D1 decision in §11. HKDF is not symmetric
in its salt and its IKM, so this is a different derived `root_key` and `mac_key`,
not a re-association of the same inputs, and a spec-conformant peer cannot
interoperate.

**Proved** as `update_spec`
(`Spqr/Specs/Authenticator/Authenticator/Update.lean`), whose postcondition is the
decided behaviour verbatim — `root_key.val ++ mac_key.val = hkdf (replicate 32 0#u8)
(self.root_key.val ++ k.val) (updateLabel ++ to_be_bytes ep) 64` with both halves 32
bytes, under the hypothesis `self.root_key.length + k.length ≤ Usize.max`. The
decided wording and the proved theorem agree, so no theorem is restated here; the
memory-size hypothesis is the "fits in memory" clause above.

Source: Spec §2.2; src/authenticator.rs:43-54
Evidence: Spqr/Specs/Authenticator/Authenticator/Update.lean

### hkdf-output-lengths: HKDF output lengths

Every production HKDF call requests 32, 64 or 96 bytes
(`authenticator.rs:51`; `unchunked/send_ct.rs:135`; `unchunked/send_ek.rs:156`;
`chain.rs:233,335,363`), within the HKDF-SHA256 limit of 8160. `hkdf_to_vec_spec`
(**Proved**) needs `okm_len ≤ 255 * 32`; each call site discharges it by
evaluation.

Source: Spec §2.2; src/authenticator.rs:51; src/v1/unchunked/send_ct.rs:135; src/v1/unchunked/send_ek.rs:156; src/chain.rs:233; src/chain.rs:335; src/chain.rs:363

### kdf-labels: Label prefix

Obligations: `label-prefix`, `kdf-ok-literal`

The five info/MAC labels (`authenticator.rs:47,68,93`,
`unchunked/send_ct.rs:131`, `unchunked/send_ek.rs:152`) share the prefix
`Signal_PQCKA_V1_MLKEM768`. There is no `PROTOCOL_INFO` constant in the code.

Decided behaviour (D6): §2.2 prescribes `PROTOCOL_INFO` as the concatenation of a
protocol identifier, a string representation of KEM and a string representation of
MAC, and leaves only the string *representations* to the implementer. The
prefix above carries the first two components and no MAC representation, so the
component set is prescribed by §2.2 rather than left to the implementer, and
the omission is not an implementer choice. That gap is recorded as **D6** in
§11, and the statement above asserts the **code** as implemented, per the
provisional D6 decision, pending a Signal ruling.

Status: **Proved** indirectly via the label constants
in `update_spec`, `mac_hdr_spec`, `mac_ct_spec`; the KDF_OK literal is not yet
covered.

Source: Spec §2.2; src/authenticator.rs:47; src/authenticator.rs:68; src/authenticator.rs:93; src/v1/unchunked/send_ct.rs:131; src/v1/unchunked/send_ek.rs:152

---

## 6. Messages (§2.3)

### message-wire-format: Wire format

Obligations: `message-codec-components`, `message-roundtrip`

`Message::serialize(m, index)` produces `messageBytes m index`
(`v1/chunked/states/serialize.rs:171-197`). Parsing is split in two. `msg_preamble`
(`lib.rs:563-590`) reads the version byte, the varint epoch (rejecting `0`) and the varint
index, and returns the remaining bytes. `Message::deserialize(epoch, from)`
(`v1/chunked/states/serialize.rs:199-219`) reads the payload tag and chunk from those bytes and
returns `Message { epoch, payload }`, ignoring trailing bytes. **Proved** as
`Message.serialize_spec`, `msg_preamble_spec` and `Message.deserialize_spec`
(`Spqr/Specs/V1/Chunked/States/Serialize/Message/`, `Spqr/Specs/Lib/MsgPreamble.lean`). The
composed roundtrip is **Proved** (#755, on `main` as `521c276`, closes #754): for `m` with `0 < m.epoch` and a `Ct1Ack` flag, if any, equal
to `true`, `serialize m i` succeeds, `msg_preamble` parses its output to a preamble with
version `1`, epoch `m.epoch` and index `i`, and `Message::deserialize` on that epoch and the
remaining bytes returns `m` (`Message.serialize_parse_roundtrip`,
`docs/statements/message-roundtrip.md`; REV-01 ACCEPT 2026-10-27, round 3 (docstring only,
matching the Lean file), `docs/statement-reviews/message-roundtrip-3.md`, SHA `8e29d7d0`; round 2
ACCEPT 2026-10-27 (docstring only),
`docs/statement-reviews/message-roundtrip-2.md`, SHA `7a07bc59`; round 1 ACCEPT 2026-10-15,
`docs/statement-reviews/message-roundtrip-1.md`, SHA `0c426d60`). The proof is in
`Spqr/Specs/V1/Chunked/States/Serialize/Message/Roundtrip.lean`; its encoder-to-decoder bridge
is `varintBlockAt_of_map` (`Serialize/EncodedBlocks.lean`), and its completeness lemmas are
`decode_varint_of_block`,
`msg_preamble_of_blocks`, `decode_chunk_of_block` and `Message.deserialize_of_bytes`.

Source: Spec §2.3; src/v1/chunked/states/serialize.rs:171-219; src/lib.rs:563-590
Evidence: Spqr/Specs/V1/Chunked/States/Serialize/Message/; Spqr/Specs/Lib/MsgPreamble.lean
Domain: the composed roundtrip is **false unrestricted**, so it is asserted on the
domain the code round-trips. The two restrictions are (1) `0 < m.epoch`: `msg_preamble`
rejects a zero wire epoch (`MsgPreamble.lean:66`, `lib.rs:575-577`); and (2) for
`payload = Ct1Ack b`, `b = true`: `deserialize` always rebuilds `Ct1Ack(true)`
(`Deserialize.lean:73`, `serialize.rs:208`). Outside them the composition is false, not
merely unproved. No length hypothesis is needed: the proof uses the completeness lemmas
`Message.deserialize_of_bytes` and `decode_chunk_of_block`, not the length-bounded
`Message.deserialize_spec` (`Deserialize.lean:65`), because a chunk block ends inside the slice;
`msg_preamble_spec` has no length hypothesis. A whole message is at most
**52 bytes** (`1 + 10 + 5 + 1 + 3 + 32`: version byte, `u64` epoch varint, `u32` index
varint, tag, `u16` chunk-index varint, 32 data bytes; model in
`Message/Serialize.lean:65-67`, `EncodeChunk.lean:45-46`, `EncodeVarint.lean:36-37`,
`SrcTranslated/Types.lean:730-732`), which is still true but no hypothesis consumes it now.
The proof also needs a `varintBytes`-to-`varintBlockAt` agreement lemma, a support lemma and
not a domain restriction. Restated 2026-10-15 for the pin move: at `d47083c` the roundtrip
was `deserialize(serialize(m, i)) = ok (m, i, _)` over a one-stage parse.
Evidence: Spqr/Specs/V1/Chunked/States/Serialize/Message/Deserialize.lean:65,66-75; Spqr/Specs/Lib/MsgPreamble.lean:59

The `index` field is the chain layer's per-message key index from
`chain.send_key` (`lib.rs:299`). §2.3 lists only `{epoch, type, data}` and
leaves the encoding to the implementer, so this is permitted, but the wire
format is SPQR-specific rather than a pure ML-KEM Braid message.

### wire-not-injective: Wire format is not injective

The converse of message-wire-format (does a byte string have at most one parse, and does a message
have at most one encoding?) is **false** for this wire format. `Message::serialize` is not
injective on messages, and the parse `msg_preamble` followed by `Message::deserialize` is not
injective on byte strings. The parse output is judged on version, epoch, index and message,
as in canonical-parse-injective. Both are witnessed:

1. **Tag collapse.** `Message { epoch: 1, payload: Ct1Ack(false) }` and
   `Message { epoch: 1, payload: Ct1Ack(true) }` have the same serialization:
   `serialize` writes only the type tag, and `MessageType::from_payload`
   (`serialize.rs:122`) maps both Booleans to `MessageType::Ct1Ack`, while
   `deserialize` always rebuilds `Ct1Ack(true)` (`serialize.rs:208`).
2. **Non-minimal LEB128.** `01 01 00 00` and `01 81 00 00 00` both parse to the preamble
   `(version 1, epoch 1, index 0, remaining [00])` and to
   `Message { epoch: 1, payload: None }`, because `decode_varint` (`lib.rs:524`) accepts a
   non-minimal block. Here even `remaining` agrees; there is no cursor since
   `dd8e6b9`. The ten-byte truncation pair (`… 80 00 …` against `… 80 02 …` in the tenth
   septet) collides the same way.
3. **Trailing bytes.** Appending bytes after the message changes only the preamble's
   `remaining`, not the version, epoch, index or message: `Message::deserialize` ignores data past the chunk
   deliberately, for forward compatibility (`serialize.rs:215-218`).

No parse stage checks the version byte (it is returned in the preamble and read by `recv`'s
negotiation, `lib.rs:365-382`), so this adds no further collision.

A negative result **discharges** this row; that is why it is stated separately from
canonical-parse-injective: what is to be recorded is that the converse fails, with the witnesses
named. Status: **Proved** (#753, on `main` as `63c4fee`): `Message.serialize_parse_not_injective` in
`Spqr/Specs/V1/Chunked/States/Serialize/Message/NotInjective.lean`, docstring and signature identical to the
ACCEPTed statement (round 5, 2026-10-27, docstring-only change from round 4). Support:
`recv_eq_of_parse_eq` (`Spqr/Specs/Lib/Recv/ParseEq.lean`) and the corollary
`recv_on_witnesses_eq`, the witness lemmas `msg_preamble_minimal_witness`,
`msg_preamble_nonminimal_witness`, `msg_preamble_trailing_witness`, and the completeness lemmas `decode_varint_of_block`,
`msg_preamble_of_blocks`, `Message.deserialize_none`.

What is *not* claimed: this is a functional-correctness row, not a security claim.
Whether the non-injectivity is exploitable depends on what is MAC'd against what is parsed
(v2 SEC-01). A code reading on 2026-10-27 (`docs/sec-01-wire-malleability.md`, libsignal
`fc90b90`) found it is not exploitable in libsignal: the `SignalMessage` MAC covers the exact
serialized bytes, including `pq_ratchet`, and the SPQR state is stored only after the MAC
check. It matters for an integrator that does not authenticate the exact bytes, or that uses
them as an identity. That result is outside the extraction and stays a cited code reading.
The SPQR half is provable: `lib.recv` depends on the bytes only through the parsed
version, epoch, index and message (a parse-equivalence support lemma for this row).

Source: src/v1/chunked/states/serialize.rs:93-153; src/v1/chunked/states/serialize.rs:171-219; src/lib.rs:507-590
Evidence: Spqr/Specs/V1/Chunked/States/Serialize/DecodeVarint.lean:46-48
Review: ACCEPT 2026-10-27 (round 5, docstring only) — docs/statement-reviews/wire-not-injective-5.md, statement docs/statements/wire-not-injective.md SHA 69dd7624957d856773fdf778c517fa25ab5fe77452e13daa6c7103583403b434. Earlier: ACCEPT 2026-10-27 (round 4, docstring only) — docs/statement-reviews/wire-not-injective-4.md, SHA 3dc598f9e220376441e3c5687e4c9d017934f775d7121e762168c8f000195b78. Earlier: ACCEPT 2026-10-15 (round 3, restated for the pin move) — docs/statement-reviews/wire-not-injective-3.md, SHA cda0cf1278c41d930b5523e53997d69d462a2bb73d7f6230ef988bda78b4269f. Earlier: ACCEPT 2026-09-15 (round 2; round 1 REVISE) against `d47083c`, docs/statement-reviews/wire-not-injective-2.md, SHA c67dbc81074ec89b10b03529bbe27c842eca9434c7a51467fdef6cdc26323f6c; all rounds logged in docs/spec-review-log.md

### canonical-parse-injective: Canonical encodings deserialize injectively

Restricted to canonical encodings (the varint blocks minimal, no trailing bytes, and the
byte string in the image of `Message::serialize`), the parse `msg_preamble` followed by
`Message::deserialize` is injective: if two such byte strings parse to the same version,
epoch, index and message, they are equal. Canonicity is a predicate to be written down, not
an adjective; it is what excludes each of the three witness families of wire-not-injective. "No trailing
bytes" means the preamble's `remaining` ends after the tag byte for the chunkless payloads and
after the chunk block for the others.

This is the half of the converse of message-roundtrip that is true and useful, and it rests on the
same `varintBytes`-to-`varintBlockAt` agreement lemma that message-roundtrip needs, which is why
both sit in Phase 3. That lemma is now `varintBlockAt_of_map` (`Serialize/EncodedBlocks.lean`, on `main` since #755). Status: **Open**; the restated statement has an ACCEPT
(round 3, against `dd8e6b9`).

Source: src/v1/chunked/states/serialize.rs:93-153; src/v1/chunked/states/serialize.rs:171-219; src/lib.rs:507-590
Evidence: Spqr/Specs/V1/Chunked/States/Serialize/DecodeVarint.lean:46-48
Review: ACCEPT 2026-10-15 (round 3, restated for the pin move) — docs/statement-reviews/canonical-parse-injective-3.md, statement docs/statements/canonical-parse-injective.md SHA 2576b7560a4dc6fb3c44acc42c6de29cf47fadb13572ac515d816a3c07b05619. Earlier: ACCEPT 2026-09-15 (round 2; round 1 REVISE) against `d47083c`, docs/statement-reviews/canonical-parse-injective-2.md, SHA 07ec125c878134612cf0cce59860fe38d9a44b6890bfc218c42ec96a8a6454e0; all rounds logged in docs/spec-review-log.md

Both rows are grounded in the code, not in the spec: §2.3 lists only
`{epoch, type, data}` and leaves the encoding to the implementer, so canonicity is
not mandated by the spec. The cited range `serialize.rs:93-153` carries the `MessageType`
enum and its `try_from` (`:95`, `:107`), `from_payload` (`:122`), and
`encode_chunk`/`decode_chunk` (`:135`, `:141`). `encode_varint` and `decode_varint` moved to
`lib.rs:509` and `lib.rs:524`, next to `msg_preamble` (`lib.rs:563`). `serialize.rs:171-219`
carries `serialize` (`:172`) and `deserialize` (`:200`).

### epoch-zero-rejected: Epoch zero rejected

`msg_preamble` returns `Err(MsgDecode)` when a non-empty message's wire epoch is 0
(`lib.rs:575-577`). **Proved** (part of `msg_preamble_spec`,
`Spqr/Specs/Lib/MsgPreamble.lean:59`: `0 < p.epoch` for a non-empty message). An empty
message yields epoch 0 with version 0 (`lib.rs:564-571`). That `msg.epoch - 1` in `recv`
(`lib.rs:462`) still cannot underflow follows from version negotiation
(`lib.rs:365-447`), which never reaches the v1 branch with version 0; that half is
**Open**.

Source: src/lib.rs:563-590; src/lib.rs:462

---

## 7. Ratcheted authenticator (§2.4)

Constants: `MACSIZE = 32` (`authenticator.rs:33`), HMAC-SHA256.

### auth-init: Init

`Authenticator::new(k, ep)` equals `update(ep, k)` applied to
`{ root_key: 0^32, mac_key: 0^32 }` (`authenticator.rs:34-41`; spec
`Authenticator.Init`). **Proved**: `new_spec` gives the same HKDF expression
as `update_spec` on the zero state.

Source: Spec §2.4; src/authenticator.rs:34-41

### mac-inputs: MAC inputs

`mac_hdr(ep, hdr) = HMAC(mac_key, "…:ekheader" ‖ ep_be ‖ hdr)` and
`mac_ct(ep, ct) = HMAC(mac_key, "…:ciphertext" ‖ ep_be ‖ ct)`, both 32 bytes
(`authenticator.rs:66-105`). The ciphertext argument is always `ct1 ‖ ct2`
(`unchunked/send_ct.rs:192-193`, `unchunked/send_ek.rs:160`), as in the spec's
`MacCt(epoch, ct1 || ct2)`; this is why `Ct1` chunks carry no MAC of their own.
**Proved**: `mac_hdr_spec`, `mac_ct_spec`.

Source: Spec §2.4; src/authenticator.rs:66-105; src/v1/unchunked/send_ct.rs:192-193; src/v1/unchunked/send_ek.rs:160

### mac-verify-accepts-own: Verify accepts own MAC

`verify_hdr(ep, hdr, mac_hdr(ep, hdr)) = Ok(())` and likewise for `ct`.
`verify_*` uses the constant-time `util::compare` (`util.rs:25-33`) and returns
`InvalidHdrMac` / `InvalidCtMac` otherwise. **Proved**: `verify_ct_spec` and
`verify_hdr_spec` state `Ok ↔ mac_* = ok expected_mac`, assuming that the received MAC has 32
bytes and that the key and the data have at most `U32.max` bytes.

The 32-byte premise is needed. `util::compare` loops over the length of its first argument
only, and `verify_hdr` / `verify_ct` pass the received MAC as that argument. Its hax `requires`
(equal lengths, `util.rs:22-24`) is not checked at either call. So a received MAC shorter than 32
bytes is compared as a prefix of the expected one, and `verify_*` can return `Ok(())` for it.
This does not happen through the public API. The decoders fix the message sizes, so the MAC
slice always has 32 bytes. On states reached from `init_a` or `init_b` that holds by
construction, and braid-machine-refinement carries these sizes in `Refines` for this reason
(PR #781). For a state decoded from bytes, `from_pb` rejects any header, `ct1` or `ct2` decoder
of another size (`send_ct/serialize.rs:18`, `send_ek/serialize.rs:52`,
`send_ek/serialize.rs:95`). The gap is only for internal states built by other means.
`Authenticator::from_pb` does not check the key lengths (`authenticator/serialize.rs:16`), so a
decoded state can still miss the 32-byte MAC-key fact of `Refines`; see
reachable-states-pb-valid.

Source: Spec §2.4; src/authenticator.rs:57; src/authenticator.rs:82; src/util.rs:25-33

### mac-failure: MAC failure

Decided behaviour (D5): on a failed `verify_hdr` (transition 6,
`unchunked/send_ct.rs:107`) or a failed `verify_ct` (transition 5,
`unchunked/send_ek.rs:160`), `States::recv` returns `Err`, and `lib.rs::recv`
propagates it to the caller without producing a new serialized state and without
producing an epoch key. In transition 5 the check runs after `decaps` and after
`auth.update`, matching the spec's order. §2.4 asks for more — a participant
"should not proceed with the ML-KEM Braid session and should negotiate a new
ML-KEM Braid session" — and the library does none of that. The statement above
asserts the **code**, per the provisional D5 decision in §11, which leaves the
library weaker than the spec until Signal rules. Status: **Open**.

**The caller contract (D5).** This is the single copy; the D5 row in §11 points
here rather than restating it.

1. *What the caller sees.* Both internal causes — `Error::InvalidCtMac` and
   `Error::InvalidHdrMac` (`authenticator.rs:13`, `authenticator.rs:15`) — become
   the one public `Error::MacVerifyFailed` through the
   `From<authenticator::Error>` impl at `lib.rs:144-148`. A caller cannot
   distinguish a header-MAC failure from a ciphertext-MAC failure and must not
   branch on the difference.
2. *What happens to the caller's state.* `lib.rs:355` takes the state by
   immutable reference (`state: &SerializedState`), and a successful
   `Recv { state, key }` is built only at the four returns `lib.rs:376-379`,
   `:408-419`, `:453-456` and `:469-483`. A MAC failure leaves `States::recv`
   through `?` at `lib.rs:460`, before the v1 return, so on the error path none is
   built: the caller's serialized state is unchanged bytes,
   no state and no key are returned, and the caller may retry the same message or
   another one against that same state.
3. *What happens to the already-updated authenticator.* This is the question the
   deviation actually raises, and the two failure paths answer it differently. In
   transition 5, `recv_ct2` consumes `self` and destructures its authenticator into
   a local `mut auth` (`send_ek.rs:144-149`), calls `auth.update(epoch, &ss)` at
   `send_ek.rs:158`, and only then calls `auth.verify_ct(epoch, &ct1, &mac)?` at
   `send_ek.rs:160`. The authenticator is therefore ratcheted before the check —
   but only in that local value, which `?` drops on failure, so it never reaches
   the caller and the caller's serialized state still holds the pre-update
   authenticator. In transition 6, `recv_header` verifies first and constructs
   `HeaderReceived` only afterwards (`send_ct.rs:107-112`), so nothing is
   advanced at all.
4. *What is not claimed.* Dropping a local value is **not** zeroization. This
   contract claims only that the updated `root_key` and `mac_key` are unreachable
   from the returned state; it makes no claim that their bytes are erased from
   memory. Nor is it a session-abort claim: the library neither tears the session
   down nor signals that a new one should be negotiated. A deployment that wants
   §2.4's behaviour must implement it in the caller — on `Error::MacVerifyFailed`,
   stop using this state and negotiate a new session — and no property in this
   catalog asserts that any caller does.

Source: Spec §2.4; src/authenticator.rs:13; src/authenticator.rs:15; src/v1/unchunked/send_ct.rs:107-112; src/v1/unchunked/send_ek.rs:144-160; src/lib.rs:144-148; src/lib.rs:355; src/lib.rs:460; src/lib.rs:469-483

---

## 8. State machine (§2.5)

`States` (`src/v1/chunked/states.rs:16-29`) has the spec's 11 variants.
Side A (`send_ek`): KeysUnsampled, KeysSampled, HeaderSent, Ct1Received,
EkSentCt1Received. Side B (`send_ct`): NoHeaderReceived, HeaderReceived,
Ct1Sampled, EkReceivedCt1Sampled, Ct1Acknowledged, Ct2Sampled. The unchunked
types in `src/v1/unchunked/` are the inner core (`uc` field) of these states,
not a separate protocol mode; `lib.rs` uses only `v1::chunked`.

### recv-epoch-dispatch: Epoch and type dispatch

Obligations: `recv-epoch-less-greater`, `recv-epoch-equal`

Every `recv` arm compares `msg.epoch` with `state.epoch()`. The table's
`msg.epoch > epoch` rows assert the **code**, not the spec's no-op, per the
provisional D2 decision in §11.

Source: Spec §2.5; src/v1/chunked/states.rs:275-533; src/v1/chunked/states.rs:514-527

| Case | Code | Spec |
|------|------|------|
| `msg.epoch < epoch` | state unchanged, `key = None` | no-op |
| `msg.epoch == epoch`, unexpected payload type | state unchanged, `key = None` | no-op |
| `msg.epoch == epoch`, expected type | transition (table below) | transition |
| `msg.epoch > epoch`, not Ct2Sampled | `Err(EpochOutOfRange)` | no-op (D2) |
| Ct2Sampled, `msg.epoch == epoch + 1` | `KeysUnsampled(epoch + 1)`, payload ignored | transition 13 |
| Ct2Sampled, `msg.epoch > epoch + 1` | `Err(EpochOutOfRange)` | no-op (D2) |

Decided statement (D2), quotable as a theorem: for every one of the eleven
`States` variants, `States::recv(state, msg)` with `msg.epoch > state.epoch()`
returns `Err(Error::EpochOutOfRange(msg.epoch))`, with the single exception of
`Ct2Sampled` at `msg.epoch == state.epoch() + 1`, which returns
`Ok { state = KeysUnsampled(state.epoch() + 1), key = None }` and ignores
`msg.payload` (`states.rs:514-527`); and with `msg.epoch < state.epoch()` it
returns `Ok { state, key = None }`, the state unchanged, for every variant. The
spec's no-op on a future epoch is asserted nowhere in this catalog.

Status: **Proved** (#663, on `main`, merged 2026-10-27 as `c32a6d8`, closes #662), over all variants,
no axioms beyond `States::recv`'s own closure. Less and Greater rows: `recv_of_lt`, `recv_of_gt`, `recv_Ct2Sampled_next_epoch`. Equal
rows: `recv_of_eq_unexpected` and `recv_of_eq_refines`. All five are in
`Spqr/Specs/Braid/StateMachine/EpochDispatch.lean`. The equal-epoch theorems compare against the
spec's `Receive` at state name and key presence; `recv_of_eq_unexpected` is total, and
`recv_of_eq_refines` holds in the if-it-returns form, with the checks stated by the code's own calls
(REV-01 ACCEPT round 10, `docs/statement-reviews/recv-epoch-equal-10.md`).

### transition-refinement: Transition refinement

Obligations: `braid-machine-refinement`, `transition-refinement-1-5`, `transition-refinement-6-13`

Each spec transition is implemented by the named code path with the same
effect on the state's epoch, authenticator and payload. Transitions 11 and 12
and the `EkSentCt1Received` send arm assert the **code**'s emission and
acceptance sets, not the spec's, per the provisional D3 and D4 decisions in §11.

`braid-machine-refinement` states this once for every transition. An abstract
machine is written from §2.5 and §2.6 with the values of each state. It takes the
primitives as parameters: the incremental KEM of §1.2, and the erasure code, `MAC`,
`PROTOCOL_INFO`, `ToBytes`, `KDF_AUTH` and `KDF_OK` of §2.2, with the authenticator of
§2.4 built from them. D2, D3 and D4 are applied as the code behaves. For primitives
that agree with the code's, `init_a` and `init_b` refine `InitAlice` and `InitBob`, and
every successful `send` or `recv` is a step of the machine with the same message and
key. Some primitives agree with the code, so the result is not vacuous. D1 and D6 are in
the code's primitives, not in the machine. The two halves `transition-refinement-1-5`
and `transition-refinement-6-13` are its proof, split by transition.

Source: Spec §1.2; Spec §2.2; Spec §2.3; Spec §2.4; Spec §2.5; Spec §2.6; src/v1/chunked/states.rs:56-64; src/v1/chunked/states.rs:115-533; src/v1/chunked/states.rs:175-186; src/v1/chunked/states.rs:465-468; src/v1/chunked/states.rs:485-496; src/v1/chunked/send_ek.rs:52-232; src/v1/chunked/send_ct.rs:60-306; src/v1/unchunked/send_ek.rs:75-173; src/v1/unchunked/send_ct.rs:90-209; src/authenticator.rs:34-105; src/incremental_mlkem768.rs:28-175; src/util.rs:20-33

| # | Spec | Code entry | Notes |
|---|------|-----------|-------|
| 1 | KeysUnsampled.Send | `states.rs` KeysUnsampled arm → `unchunked/send_ek.rs` `send_header` | header = `hdr ‖ mac_hdr(epoch, hdr)` |
| 2 | KeysSampled.Receive Ct1 | `states.rs:294` | |
| 3 | HeaderSent.Receive Ct1 (complete) | `states.rs:312` | |
| 4 | Ct1Received.Receive Ct2 | `states.rs:337` | |
| 5 | EkSentCt1Received.Receive Ct2 (complete) | `states.rs:355` → `recv_ct2` | decaps, KDF_OK, `auth.update`, `verify_ct(ct1 ‖ ct2)`, key emitted, epoch + 1 |
| 6 | NoHeaderReceived.Receive Hdr (complete) | `states.rs:386` → `recv_header` | `verify_hdr` before constructing HeaderReceived |
| 7 | HeaderReceived.Send | `states.rs:203` → `send_ct1` | encaps1, KDF_OK, `auth.update`, key emitted |
| 8–10 | Ct1Sampled.Receive Ek / EkCt1Ack | `states.rs:418` → `recv_ek_chunk` | ek-integrity on completion |
| 11 | Ct1Acknowledged.Receive EkCt1Ack | `states.rs:485` | decided (D4): accepts `Ek` as well as `EkCt1Ack`, both routed to `recv_ek_chunk` (`states.rs:490-496`) |
| 12 | EkReceivedCt1Sampled.Receive EkCt1Ack | `states.rs:464` | decided (D3): accepts `Ct1Ack(true)` as well as `EkCt1Ack` (`states.rs:465-468`) |
| 13 | Ct2Sampled.Receive epoch + 1 | `states.rs:514-527` | |

Status: braid-machine-refinement is **Proved**, merged as #781 (closes #780) on 2026-11-05
(`58224c9`), as `init_refines`, `send_refines`, `recv_refines` and `run_refines`
(`Spqr/Specs/Braid/StateMachine/Refinement.lean`), with the machine in
`Spqr/Specs/Braid/StateMachine/Model.lean` and D2–D4 as `BraidModel.Deviation`
(`Spqr/Specs/Braid/Deviations.lean`; the namespace was `Braid` until #826). Since #816,
`recv_refines` and `run_refines` no longer assume `MlkemSizes` (see kem-constants).
`codeAgrees_exists` shows that some primitives agree with the code. The closures add only
`hkdf_to_slice_spec`, `hmac_sha256_tag32_spec` and the Aeneas `core.fmt.Formatter` stub beyond
Lean's axioms and the S-16 artifacts. Review: ACCEPT 2026-11-02 (round 8),
`docs/statement-reviews/braid-machine-refinement-8.md`, statement SHA `d1434b22`.
`transition-refinement-1-5` and `transition-refinement-6-13` are **Open**.

Three later results on `main` extend it. They have no catalog rows of their own; their
statement records are in `docs/statements/`:

1. Reachable shapes (#831, `2de12c3`, closes #784): `reachable_shapeInv`
   (`Spqr/Specs/Braid/StateMachine/ShapeInvariant.lean`). If `k.length + 32 ≤ Usize.max`, then
   `init_a k` and `init_b k` succeed, and every state that a run reaches from either result
   satisfies `ShapeInv`: 32-byte authenticator keys, the ML-KEM 768 lengths of the stored byte
   vectors, 3, 36, 30 or 5 points or coefficients in every encoder slot, and decoders that need
   48, 576, 480 or 80 points, are not complete and keep every slot sorted. ACCEPT 2026-12-04,
   round 4, `docs/statement-reviews/reachable-states-invariant-4.md`.
2. Seeded runs (#830, `f07835b`, closes #787): `run_refines_seeded` and `send_refines_fill`
   (`Spqr/Specs/Braid/StateMachine/SeededRun.lean`). The randomness of each machine `Send()` is
   the buffer that `fill_bytes` returned to the matching `States.send` call. `seededAgrees` proves
   the premise `SeededAgrees` for `seededPrims`, whose `KeyGen` and `Encaps1` are libcrux
   `from_seed` and `encapsulate1` through the FIPS 203 models. ACCEPT 2026-11-16, round 1,
   `docs/statement-reviews/seeded-tape-runs-1.md`.
3. Step totality (#847, `8d6a1ff`, closes #785): `send_ok`, `recv_ok` and `recv_err`
   (`Spqr/Specs/Braid/StateMachine/StepTotality.lean`), for a state with `ShapeInv` that refines
   a machine state. With `SeededAgrees` and a buffer of the right length, `send` returns `Ok`
   with the machine's `Send()` step. With `CodeAgrees` and an epoch whose successor fits in a
   `u64`, `recv` returns `Ok` with the machine's step wherever the machine's `Receive()`
   accepts, and returns `Err`, not a panic, wherever it rejects. ACCEPT 2026-12-07, round 3,
   `docs/statement-reviews/step-totality-3.md`.

Decided statement for the send arms (D3), quotable as a theorem: every send arm
other than 1 and 7 emits the payload type the spec prescribes, except
`EkSentCt1Received::send`, which emits `MessagePayload::Ct1Ack(true)` at the
state's own epoch and leaves the state and key unchanged (`states.rs:175-186`)
where the spec emits `None`; `Ct1Ack(false)` is emitted by no arm. Decided
statement for the receive arms (D3, D4): transition 12 accepts
`Ct1Ack(true) | EkCt1Ack(_)` and transition 11 accepts `Ek | EkCt1Ack`, in both
cases a strict superset of the spec's single accepted type, with any other
payload at the matching epoch leaving the state unchanged. The `EkSentCt1Received` send
arm is covered by `send_refines` (PR #781): the machine's `EkSentCt1Received` arm sends
`Ct1Ack` at the state's epoch with no key and the state unchanged.

State contents match the spec's per-state lists, with one representational
difference: `ek_seed` and `hek` are held as a single 64-byte `hdr`
(`chunked/send_ct.rs:95-97` copies `hdr ‖ mac` into two vectors at `HEADER_SIZE`; libcrux reads
the seed and hash out of `hdr`).

### structural-liveness: Structural liveness

Decided statement (D2), quotable as a theorem: from
`(KeysUnsampled_A(e), NoHeaderReceived_B(e))`, every fair **in-order**
interleaving of `send`/`recv` with every message eventually delivered reaches
`(NoHeaderReceived_A(e+1), KeysUnsampled_B(e+1))`, and every reachable state pair
has a next step (§2.6: "Alice and Bob will always be able to make forward
progress as long as fresh messages are delivered"; Fig. 2 gives the reachable
pairs).

In-order delivery is a hypothesis of that statement, not a caveat on it. Under
the provisional D2 decision in §11 the properties assert the code, where a
message with `msg.epoch > state.epoch()` is `Err(EpochOutOfRange)` rather than
the spec's no-op, so a delivery that runs ahead of the receiver's epoch ends the
run in an error instead of leaving the state untouched, and liveness cannot be
claimed for it. One `Greater` arm is exceptional and the claim depends on it:
`Ct2Sampled` at exactly `msg.epoch == epoch + 1` transitions to
`KeysUnsampled(epoch + 1)` (`states.rs:514-527`), which is how side B carries the
epoch forward and reaches `KeysUnsampled_B(e+1)`. Status: **Open**, no statement.

Needs, beyond the D2 decision and initial-states:

1. A two-party model: two runs, a channel and a fairness condition. None exists; `Run` is one
   party.
2. kem-correctness, with its noise premise. In transition 5 the receiver decapsulates, updates its
   authenticator with the result and then checks the MAC on `ct1 ‖ ct2` (`unchunked/send_ek.rs:150-160`).
   If its shared secret differs from the sender's, the check fails and the run ends in `Err`.
   The header MAC of the next epoch depends on the same update. So liveness across epochs needs
   both parties' authenticators to agree at every epoch, which is session-key-agreement's
   argument, and holds only under the K-PKE noise bound.
3. The converse of braid-machine-refinement: `send` succeeds on every reachable state, and
   `recv` succeeds wherever the machine's `Receive()` does. Proved by #847 (`send_ok`,
   `recv_ok`, see transition-refinement) for states with `ShapeInv`, which every reachable state
   satisfies (#831).
4. Decoder completion: erasure-decode-any-n (proved for the four message lengths, #845), and
   that the encoder emits distinct codewords (`nextChunks_index_ne`, #817, for calls fewer than
   2^16 apart), so that enough in-order chunks complete each decoder.

Items 3 and 4 are on `main`. Items 1 and 2 are open.

Source: Spec §2.6; src/v1/chunked/states.rs:115-533

### premature-ack-stall: A premature acknowledgement stalls the epoch

structural-liveness covers honest runs only. This row records what happens off them: one
acknowledgement that B gets before A decoded ct1 stops the epoch for good. The
row is a negative result, like wire-not-injective, and a witness discharges it.

Take A in `HeaderSent(e)`, which still decodes ct1, and B in
`EkReceivedCt1Sampled(e)`, which has all of ek. If A sends every `Ek` chunk before
enough `Ct1` chunks arrive, an honest run reaches this pair. If B now receives
`Ct1Ack(true)` or `EkCt1Ack` at epoch `e`, it moves to `Ct2Sampled(e)`
(`states.rs:459-479`). After that:

1. B's `send` emits only `Ct2` chunks (`states.rs:259-271`).
2. A's `send` in `HeaderSent` emits only `Ek` chunks (`states.rs:150-161`).
3. A's `recv` in `HeaderSent` at epoch `e` acts only on `Ct1` and leaves the state
   unchanged otherwise (`states.rs:307-332`).
4. B's `recv` in `Ct2Sampled` at epoch `e` leaves the state unchanged for every
   payload (`states.rs:514-530`). Only a message at `e + 1` moves it, and A never
   sends one from `HeaderSent`.

Take any run that delivers only messages sent after the acknowledgement, in any
order and any number of times. In it A stays in `HeaderSent(e)`, B stays in
`Ct2Sampled(e)`, and neither emits a key. If a `Ct1` chunk that B sent earlier is
still in flight and completes A's decoder, the run does not stall. The statement
excludes those messages.

The spec has the same exposure. §2.5 transition 12 accepts `EkCt1Ack` in
`EkReceivedCt1Sampled`, so a forged `EkCt1Ack` leads to the same deadlock under the
spec. D3 adds `Ct1Ack(true)` as a second trigger. It does not add a failure mode.

Neither trigger comes from the peer's `send` in a normal run (PR #663, Deviation
`ct1ack-accepted`), because the peer emits `Ct1Ack(true)` and `EkCt1Ack` only after it
decoded ct1. The examples in that PR have the peer in `EkSentCt1Received`. There §2.5
stalls, while the code takes transition 12 and sends `Ct2` chunks that the peer
accepts. Those examples are a different case from this row. So the
trigger is a forged message or a call with an older state. Signal authenticates
SPQR messages in the outer ratchet, and SCKA Def. 3.1 is stated over honest runs,
so this is outside the SCKA model. The row records what one off-run message does,
for the D3 ruling. It is not a security claim.

What is not claimed: first, that a run of successful calls from `initial_state`
reaches the pair. That needs initial-states and the success of the sends that sample keys.
Second, that no other off-run message has the same effect.

Status: **Open**; statement drafted
(`docs/statements/premature-ack-stall.md`), review pending.

Source: Spec §2.5; src/v1/chunked/states.rs:150-161; src/v1/chunked/states.rs:259-271; src/v1/chunked/states.rs:307-332; src/v1/chunked/states.rs:459-479; src/v1/chunked/states.rs:514-530

### ek-integrity: Encapsulation-key integrity

Whenever the `ek_decoder` completes, `ek_matches_header(ek, hdr)` is checked
before `ek` is used, and failure returns `Err(ErroneousDataReceived)`.
Single call site `Ct1Sent::recv_ek` (`unchunked/send_ct.rs:160-169`), reached
from `Ct1Sampled` and `Ct1Acknowledged` with either `Ek` or `EkCt1Ack`
chunks (four combinations). Status: **Open**; the meaning of the check is
kem-header-binding.

Source: Spec §2.5; src/v1/unchunked/send_ct.rs:160-169

### decoder-sizes: Decoder sizes

Decoders are created with the spec's message sizes: header
`HEADER_SIZE + MACSIZE` (`chunked/send_ct.rs:72-73`, `chunked/send_ek.rs:212-213`),
ek `ENCAPSULATION_KEY_SIZE` (`chunked/send_ct.rs:99`), ct1 `CIPHERTEXT1_SIZE`
(`chunked/send_ek.rs:87`), ct2 `CIPHERTEXT2_SIZE + MACSIZE`
(`chunked/send_ek.rs:171-172`). Status: **Open** as a row of its own. Its content is proved
inside other invariants. braid-machine-refinement (PR #781) proves the point counts where
`init_a`, `init_b`, `send` and `recv` build these decoders: 48 points for the header decoder,
480 for `ct1` and 80 for `ct2` (from `PolyDecoder::new`, which needs `len_bytes / 2` points).
Since #816 the `ek` decoder's 576 points no longer need the `MlkemSizes` premise. `ShapeInv`
(#831) carries all four counts along every run from `init_a` or `init_b`. No theorem states the
five construction sites on their own.

Source: Spec §2.2; src/v1/chunked/send_ct.rs:72-73; src/v1/chunked/send_ct.rs:99; src/v1/chunked/send_ek.rs:87; src/v1/chunked/send_ek.rs:171-172; src/v1/chunked/send_ek.rs:212-213

### key-epoch: Key epoch

The emitted `EpochSecret.epoch` is the epoch being negotiated: in
transition 7 it is `state.epoch`; in transition 5 it is the pre-increment
epoch while the new state carries `epoch + 1` (`unchunked/send_ek.rs:163-166`).
This is the value `chain.add_epoch` asserts to be `current_epoch + 1`
(add-epoch). Status: **Proved** (#574, on `main`) as support lemmas of
epoch-uniqueness (`send_key_epoch`, `recv_key_epoch`), not as a target of its own: each theorem is
about one call, which the statement review ruled Single path
(`docs/statement-reviews/key-epoch-1.md`).

Source: Spec §2.5; src/v1/chunked/states.rs:203-220; src/v1/chunked/states.rs:361-369; src/v1/unchunked/send_ek.rs:163-166

---

## 9. Initialization (§2.6)

### initial-states: Initial states

`initial_state` with direction A2B yields `KeysUnsampled { epoch: 1, auth:
Authenticator::new(k, 1) }`, with B2A `NoHeaderReceived { epoch: 1, auth:
Authenticator::new(k, 1), header_decoder }` (`initial_state`, `lib.rs:211-235`, which
calls `init_inner`, `lib.rs:197-208`; `unchunked/send_ek.rs:78-79`,
`unchunked/send_ct.rs:94-95`). Status: **Open**. `initial_state_spec_v1` and `init_inner_spec_v1`
(#678, `Spqr/Specs/Lib/InitialState.lean`, `InitInner.lean`) give the dispatch to `init_a` /
`init_b` and the encoding (under the premise `EncodeReturns` since #857). `init_a_spec` and
`init_b_spec` (#820, #822, `Spqr/Specs/V1/Chunked/States/States/InitA.lean`, `InitB.lean`) give
epoch 1 and the two 32-byte authenticator keys of the HKDF derivation from the zero root key at
epoch 1. What is left is to compose the two through the encoding.

Source: Spec §2.6; src/lib.rs:197-235; src/v1/unchunked/send_ek.rs:78-79; src/v1/unchunked/send_ct.rs:94-95

### version-negotiation: Version negotiation

Not in the spec. Let `cur` be our state's version and `min` the negotiation
record's `min_version`, or `cur` when there is no record. `recv` returns
`Error::MinimumVersion` if the peer's version byte is below `min` (an empty message
is version 0, `lib.rs:564-571`). It returns `Error::VersionMismatch` if the peer's
version differs from `cur`, there is no record and `cur ≠ 0`. It returns `Ok` with an
empty state and no key if `cur = 0`. Otherwise a peer version above ours returns the
chain key of epoch 0 at the message's index and keeps the record (`lib.rs:383-420`),
and a peer version below ours re-initialises the inner state at the peer's version and
drops the record (`lib.rs:422-446`). With no record, a lower peer version therefore gets
`MinimumVersion`, not `VersionMismatch` as at `d47083c`. Status: **Open**.

Source: src/lib.rs:365-447

---

## 10. Chain layer (`chain.rs`, outside the spec)

The chain turns each SCKA key into per-message keys (SCKA Fig. 2). Properties
here are grounded in the code.

| Name | Statement | Source | Status |
|------|-----------|--------|--------|
| add-epoch | `add_epoch(es)` with `es.epoch = current_epoch + 1` sets `current_epoch = es.epoch`, derives `next_root` and the new link's send/recv seeds from HKDF(`next_root`, `es.secret`, 96), appends one link, leaves `dir`, `send_epoch`, `params` unchanged | `src/chain.rs:356-375` | **Proved** `add_epoch_spec` (`Spqr/Specs/Chain/Chain/AddEpoch.lean`) |
| send-key-epoch-decreased | `send_key(epoch)` with `epoch < send_epoch` returns `Err(SendKeyEpochDecreased(send_epoch, epoch))` | `src/chain.rs:390-393` | **Proved** `send_key_spec`, first case (`Spqr/Specs/Chain/Chain/SendKey.lean`, #546) |
| chain-direction-key | `ChainEpochDirection::key(at)`: `at > ctr ∧ at - ctr > max_jump` → `Err(KeyJump(ctr, at))`; `at = ctr` → `Err(KeyAlreadyRequested(at))`; `at < ctr` → `prev.get` | `src/chain.rs:248-261` | **Proved** `key_spec_greater_jump`, `key_spec_equal`, `key_spec_less` (`Spqr/Specs/Chain/ChainEpochDirection/Key.lean`) |
| epoch-idx | `epoch_idx(e)`: `Ok(links.len() - 1 - (current_epoch - e))` iff `e ≤ current_epoch` and the difference is below `links.len()`, else `Err(EpochOutOfRange(e))` | `src/chain.rs:378-388` | **Proved** `epoch_idx_spec` (`Spqr/Specs/Chain/Chain/EpochIdx.lean`) |
| send-key-gc | When `send_key` moves `send_epoch` forward it pops links older than `EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH = 1` and clears the send seed of every earlier link; receive seeds are untouched, and `KeyHistory` entries are removed on `get` or trimmed by `gc` | `src/chain.rs:395-406`; `src/chain.rs:318`; `src/chain.rs:145-168`; `src/chain.rs:200` | **Open** |
| key-history-alignment | `KeyHistory.data.len() % 36 = 0` (`KEY_SIZE = 4 + 32`, `chain.rs:130`) is preserved by `add`, `get`, `gc` | `src/chain.rs:128-208` | **Proved** (`add_spec`, `get_loop_spec`, `gc_loop_spec` carry the alignment) |
| key-history-get-after-add | `get` after `add` of a fresh counter returns the stored 32-byte key and removes the entry | `src/chain.rs:184-207` | **Open**; `get_loop_spec` gives the per-slot behaviour |
| chain-pb-roundtrip | `Chain::from_pb(c.into_pb()) = ok c` for every `c` whose links each hold an empty or 32-byte `next` in both directions (`chain.rs:308-310` rejects any other length) | `src/chain.rs:299-316`; `src/chain.rs:424-462` | **Open** over the extracted functions. Proved on the functional models (`roundtrip_fromPb_intoPb`, `Spqr/Specs/Chain/Chain/FunctionalModels.lean:206`), which `from_pb_spec` and `into_pb_spec` link to the code; the composition is not stated. The model theorem also assumes `links.head = 0` and `links.length = links.buf.length`: these are hypotheses about the Lean `VecDeque` layout, not part of the Rust statement, since Rust `VecDeque` equality ignores layout. The code-level theorem must remove them or compare up to layout |
| chain-epoch-sync | Along any run of one party's state machine, feeding the emitted keys in order to `add_epoch` never fails, the `assert!(epoch_secret.epoch == self.current_epoch + 1)` included, provided the chain starts one epoch behind the run (`current_epoch + 1 = keyFloor s`, true for `Chain::new` with either init state) and the link buffer has room; the chain ends one behind the run. Over the state machine and `add_epoch` only: no `send_key`/`recv_key`, no serialization, chain present | `src/lib.rs:295-299`; `src/lib.rs:463-466`; `src/chain.rs:356-375`; `src/chain.rs:333-354` | **Open**; statement drafted (`docs/statements/chain-epoch-sync.md`), review pending; needs epoch-uniqueness and add-epoch |

Finding: the original states-pb-roundtrip statement, `States::from_pb(States::into_pb(s)) = ok s`
for all 11 variants, is **false as written** (found 2026-09-15), for
two independent reasons (a third was found later, #567). The row was first annotated rather than
restated, with the corrected statement deferred to Phase 7 (STRUCT-03, ROADMAP Phase 7
criterion 3). The `### states-pb-roundtrip:` section below is that restatement (2026-10-30).
Its review accepted it the same day. PR #842 (2026-12-07) later proved the round trip under its
own predicate `WellFormed`; see the row.

1. `PolyDecoder::into_pb` narrows `pts_needed` with `as u32`
   (`src/encoding/polynomial.rs:819`). The decoder's functional-model `WellFormed` requires
   `pts_needed ≤ U32.max` for this reason
   (`Spqr/Specs/Encoding/Polynomial/PolyDecoder/FunctionalModels.lean:152`). A decoder above
   that bound has no roundtrip.
2. The unchunked deserializers gate on stored byte-vector lengths while `into_pb`
   copies those vectors verbatim. `Ct1SentEkReceived::from_pb` requires
   `pb.es.len() == 2080 && pb.ct1.len() == 960 && pb.ek.len() == 1152`
   (`src/v1/unchunked/send_ct/serialize.rs:85`) whereas `into_pb` copies `es`, `ek`
   and `ct1` as they stand (`src/v1/unchunked/send_ct/serialize.rs:75-81`).
   Concretely: a `Ct1SentEkReceived` whose `es`, `ek` and `ct1` are empty vectors
   serializes successfully and then fails to deserialize with `Error::StateDecode` —
   with no `PolyDecoder` involved.
3. (#567) `Poly::deserialize` rejects the empty byte string, and `Poly::serialize` of a
   polynomial with no coefficients produces it (`deserialize_empty_is_err`,
   `Spqr/Specs/Encoding/Polynomial/Poly/Deserialize.lean:213`). A `PolyEncoder` in the
   `Polys` state holding such a polynomial does not round-trip through
   `into_pb`/`from_pb`. The state is inhabited in the Lean type, but no reachable state has it:
   `ShapeInv` (#831) gives every encoder slot 3, 36, 30 or 5 points or coefficients.

Reason 2 is why representability alone does not rescue the row. The corrected
statement needs a full state-validity invariant — per-deserializer field lengths, the
variant-specific decoder-size checks such as
`src/v1/chunked/send_ct/serialize.rs:20-26`, and representability — which is Phase 7's
design work, where the per-variant specs are written anyway. Phase 7 does not start
from nothing on the field-length half: the source already states it. The
`Ct1SentEkReceived` struct sits under `#[hax_lib::attributes]` and carries
`#[hax_lib::refine(es.len() == 2080)]`,
`#[hax_lib::refine(ek.len() == 1152)]` and
`#[hax_lib::refine(ct1.len() == 960)]`
at `src/v1/unchunked/send_ct.rs:76,78,80` — exactly reason 2's three lengths. Aeneas does not carry `refine` into the extracted
Lean type, which is why the empty-vector term is inhabited there and the
counterexample stands, so Phase 7's work on this half is transporting an invariant the
code already asserts rather than inventing one. The variant-specific decoder-size
checks and representability were still open design then. PR #842 settled them as the
per-state `FunctionalModels.WellFormed` predicates. `States` protobuf injectivity is a
corollary of this row on that domain, not a separate property.

### states-pb-roundtrip: Chunked state protobuf round trip

Restated 2026-10-30. The original statement, formerly a row of the table above, is false as
written (see the `Finding:` above). Statement record: `docs/statements/states-pb-roundtrip.md`, ACCEPT 2026-10-30
(`docs/statement-reviews/states-pb-roundtrip-1.md`).

Assume that libcrux reports the ML-KEM 768 sizes (`Ciphertext1::<960>::len() = 960`,
`Ciphertext2::<128>::len() = 128`, `pk2_len() = 1152`). Take a chunked state `s` that is valid
for the protobuf form:

1. Each byte vector of its unchunked part has the length that the unchunked `from_pb` checks
   (`dk` 2400, `ek` 1152, `ct1` 960, `hdr` 64, `es` 2080, whichever the state has).
2. Each polynomial encoder in it has no polynomial without coefficients, and its coefficient
   vectors are short enough for `into_pb` to size its buffers.
3. Each polynomial decoder in it has the `pts_needed` that the state's `from_pb` checks (480
   for `HeaderSent`, 80 for `EkSentCt1Received`, 48 for `NoHeaderReceived`, 576 for
   `HeaderReceived`, `Ct1Sampled` and `Ct1Acknowledged`), holds strictly increasing abscissae
   in every slot, and has slots short enough for `into_pb`.

Then `States::into_pb(s)` succeeds, and `States::from_pb` on its output returns `Ok(s)`. As a
corollary, `States::into_pb` is injective on valid states. Off the domain the round trip
fails in four ways, each with a witness that breaks one condition only: a wrong byte-vector
length and an empty encoder polynomial give `Err(StateDecode)`, a wrong `pts_needed` that fits
in `u32` gives `Err(MsgDecode)`, and a `pts_needed` above `u32::MAX` comes back narrowed, as
`Ok` of a different state.

What is not claimed: that the states the protocol reaches are valid. That is the separate
row reachable-states-pb-valid, and lifting this row to `spqr::send` and `spqr::recv` needs it.

Status: **Open** as stated. PR #842 (`77e3634`, 2026-12-07, closes #568) finished the
functional models of all 26 `into_pb`/`from_pb` pairs of the crate. For `States` it gives
`into_pb_spec` (under three overflow premises on the encoder and decoder sizes) and
`from_pb_spec` (total), which pin the code to the models, and the model round trips
`roundtrip_fromPb_intoPb` under `WellFormed` and `roundtrip_intoPb_fromPb` under `Canonical`
(`Spqr/Specs/V1/Chunked/States/Serialize/States/`). The code-level round trip is their
composition. `ShapeInv.into_pb_from_pb` (#846) carries it out for states with `ShapeInv`; no
theorem states it over the accepted domain, and the four off-domain witnesses are not proved.
The size premise of the accepted statement is now a theorem (#816). Restating the row over
`WellFormed` would close it, and needs a new review.

Source: src/v1/chunked/states/serialize.rs:10-90; src/v1/chunked/send_ek/serialize.rs:10-112; src/v1/chunked/send_ct/serialize.rs:11-151; src/v1/unchunked/send_ek/serialize.rs:9-93; src/v1/unchunked/send_ct/serialize.rs:9-113; src/encoding/polynomial.rs:35-47; src/encoding/polynomial.rs:332-366; src/encoding/polynomial.rs:562-641; src/encoding/polynomial.rs:817-866; src/incremental_mlkem768.rs:8-15; src/authenticator.rs:34

### reachable-states-pb-valid: Reachable states survive the chunked protobuf round trip

Restated 2026-12-07 (round 4) for issue #790. Round 1 concluded `States.PbValid` under a
size premise. Neither exists on `main` any more: PR #842 (#568) proved the `States` round
trip under its own predicate `States.FunctionalModels.WellFormed`, and PR #816 removed the size
premise. PR #831 (#784) proved that every reachable state satisfies the shape invariant
`ShapeInv`. Rounds 2 and 3 also stated the prost round trip of the saved `PqRatchetState`.
The user ruled on 2026-12-07 to drop it from this row (see "What is not claimed").

The public API saves a chunked state by calling `States::into_pb`, and the next call restores
it with `States::from_pb` (`src/v1/chunked/states/serialize.rs:10-90`). This row says that a
reachable state survives this. Take a state `s` that satisfies `ShapeInv`. Then `s` meets the
premises of the merged `States` round trip, so `States::into_pb(s)` succeeds and
`States::from_pb` on its output returns `Ok(s)`. The same holds for every state at the end of a
run of successful `send` and `recv` calls from the result of `States::init_a` or
`States::init_b` (`src/v1/chunked/states.rs:58-64`, `:115-533`), since such a state satisfies
`ShapeInv`. Statement record: `docs/statements/reachable-states-pb-valid.md`.

What is not claimed: states that do not satisfy `ShapeInv`, states decoded from bytes that a
party did not write, `into_pb` injectivity, the off-domain failures that the
states-pb-roundtrip record lists, and the prost encoding and `decode_state` reload of the whole
`PqRatchetState`. The reload needs the saved bytes to be non-empty, which the prost axioms do
not give. It belongs with the API-level results that need it.

Status: **Proved** (#846, on `main` as `fb412b3`, 2026-12-12, closes #790) in
`Spqr/Specs/Braid/StateMachine/PbRoundtrip.lean`: `ShapeInv.into_pb_from_pb` for every state
with `ShapeInv`, through `ShapeInv.wellFormed`, and `run_from_init_into_pb_from_pb` for every
state at the end of a run from `init_a k` or `init_b k`, under `k.length + 32 ≤ Usize.max`.
Review: ACCEPT 2026-12-07, round 4, `docs/statement-reviews/reachable-states-pb-valid-4.md`
(statement SHA `70652a0f`); round 1 ACCEPT (2026-10-30) superseded. Builds on
`reachable_shapeInv` (#831) and the `States` round trip of #842. Supports
braid-machine-completeness (#782), and the API forms of api-epochs-consecutive,
message-keys-unique and chain-epoch-sync.

Source: src/v1/chunked/states/serialize.rs:10-90; src/v1/chunked/states.rs:58-64; src/v1/chunked/states.rs:115-533

chain-pb-roundtrip was **false as originally written** after upstream v1.6.0:
`ChainEpochDirection::from_pb` (`src/chain.rs:307-316`) rejects a `next` that is neither
empty nor 32 bytes, while `into_pb` copies it verbatim (`src/chain.rs:299-305`), so a
chain holding such a link does not round-trip. The restated row adds that domain.
`roundtrip_fromPb_intoPb` (#578) proves it on the functional models, under two further
`VecDeque` layout hypotheses that the row records but does not adopt as domain. `params` is already the protobuf type (`src/chain.rs:120`), so no
default-collapsing applies.

Note on §3.8 (epoch wraparound). Epochs are `u64`. The code excludes
wraparound by assumption (`hax_lib::assume!(current_epoch < u64::MAX)` in
`add_epoch`, `assume!(epoch < u64::MAX)` in `recv_ct2`), `Cargo.toml` sets no
`overflow-checks`, and the Lean theorems take non-overflow as a hypothesis. It
is not proved anywhere and does not need to be at 64 bits; state it as an
assumption.

### message-keys-unique: Message keys are not reused

Take any sequence of successful public API calls by one party, as in
api-epochs-consecutive. Then `spqr::send` never returns two message keys with the same
epoch and index. And `spqr::recv` never returns a message key for an epoch and index that
an earlier call in the sequence already returned. The claim is about the labels, epoch and
index, only. A proof that the key values differ needs a collision assumption on HKDF, and
the catalog has no such axiom.

Send side: `Chain::send_key` rejects an epoch below `send_epoch` (send-key-epoch-decreased)
and takes the next counter of that epoch's send chain (`src/chain.rs:390-414`). Receive
side: `ChainEpochDirection::key` returns `KeyAlreadyRequested` for the current counter and
takes an older key out of the `KeyHistory` (`src/chain.rs:248-297`, `src/chain.rs:185-207`).
This side needs key-history-get-after-add, and an invariant that the `KeyHistory` never holds
two entries for one counter.

What is not claimed: runs after a rollback, which replay the keys (see the note on
epoch-uniqueness).

Status: **Open**. No statement yet. Needs api-epochs-consecutive, key-history-get-after-add
and chain-direction-key.

Source: SCKA Fig. 2; src/lib.rs:295-300; src/lib.rs:400-412; src/lib.rs:460-468; src/chain.rs:128-207; src/chain.rs:248-297; src/chain.rs:390-422

---

## 11. Deviations from the spec

Each deviation has a stable ID and a short name. PR text uses the name, because readers there
do not have this catalog. In Lean, D2, D3 and D4 are the constructors `futureEpochError`,
`ct1AckAccepted` and `lateEkChunk` of `BraidModel.Deviation` (`Spqr/Specs/Braid/Deviations.lean`,
PR #781, renamed from `Braid.Deviation` in #826), whose docstrings carry the comparison with §2.5. Declarations that state or follow one
carry `@[braid_deviation …]`, which Lean checks against the constructors. D1, D6 and D8 are not
in `BraidModel.Deviation`: they live in the code's primitives (`CodeAgrees` in
`Spqr/Specs/Braid/StateMachine/Relation.lean`), not in the machine. D7 is not in it either: it is
in `lib.rs`, and neither the code's `States` nor the abstract machine returns the epoch it is
about.

| ID | Name | Where | Spec | Code | Impact | Source |
|----|------|-------|------|------|--------|--------|
| D1 | `kdf-auth-salt` | `Authenticator::update` (`authenticator.rs:43-54`) | KDF_AUTH: salt = `root_key`, IKM = `update_key` | salt = `[0u8; 32]`, IKM = `root_key ‖ update_key` | Different key bytes. Not a weakness, but a spec-conformant peer cannot interoperate. Needs a decision from Signal on which side is authoritative. | Spec §2.2; `src/authenticator.rs:43-54` |
| D2 | `future-epoch-error` | every `recv` arm | `msg.epoch > epoch` ignored | `Err(EpochOutOfRange)` (except Ct2Sampled at `epoch + 1`) | Tightening; a future-epoch message is an error instead of a no-op. | Spec §2.5; `src/v1/chunked/states.rs:275-533` |
| D3 | `ct1ack-accepted` | `EkSentCt1Received.send` (`states.rs:182`), `EkReceivedCt1Sampled.recv` (`states.rs:465-468`) | sends `None`; accepts only `EkCt1Ack` | sends `Ct1Ack(true)`; accepts `Ct1Ack(true)` too | §2.3 defines the `Ct1Ack` type but §2.5 never uses it; the code does. `Ct1Ack(false)` is never emitted. Motivation is robustness to a lost acknowledgement; no reachable state pair of the spec machine deadlocks without it. | Spec §2.3; Spec §2.5; `src/v1/chunked/states.rs:182`; `src/v1/chunked/states.rs:465-468` |
| D4 | `late-ek-chunk` | `Ct1Acknowledged.recv` (`states.rs:485-493`) | accepts `EkCt1Ack` | also accepts `Ek` chunks | Out-of-order delivery; comment at `states.rs:486-489`. Integrity still checked by ek-integrity. | Spec §2.5; `src/v1/chunked/states.rs:485-493` |
| D5 | `mac-failure-no-abort` | MAC failure (§2.4) | "should not proceed with the session and should negotiate a new session" | returns `Err`; caller keeps the previous state and may retry | Weaker than the spec; the session is not aborted by the library. | Spec §2.4; `src/v1/unchunked/send_ct.rs:107`; `src/v1/unchunked/send_ek.rs:160` |
| D6 | `protocol-info-no-mac` | the `PROTOCOL_INFO` label literal, at its five sites (`authenticator.rs:47,68,93`, `unchunked/send_ct.rs:131`, `unchunked/send_ek.rs:152`) | §2.2 prescribes `PROTOCOL_INFO` as the concatenation of a protocol identifier, a string representation of KEM and a string representation of MAC, `_`-delimited — the spec's own example is `MyProtocol_MLKEM768_SHA-256`. Only the string *representations* are defined by the implementer; the component set is prescribed. | `Signal_PQCKA_V1_MLKEM768` — a protocol identifier and a KEM representation, and no MAC representation | `PROTOCOL_INFO` feeds both KDF_AUTH and KDF_OK, so a spec-conformant peer building a three-component literal derives a different `root_key`, a different `mac_key` and different session keys, and **cannot interoperate** — the same class as D1, not a naming preference. A second, latent consequence: with the MAC component omitted, two deployments that differ only in their MAC derive identical keys, so the literal does not domain-separate them. That one is dormant today because SPQR fixes MAC = HMAC-SHA256. | Spec §2.2; `src/authenticator.rs:47`; `src/v1/unchunked/send_ct.rs:131`; `src/v1/unchunked/send_ek.rs:152` |
| D7 | `receiving-epoch-from-message` | `spqr::recv` (`lib.rs:462`); `spqr::send` (`lib.rs:299`) for comparison | `Receive` returns `receiving_epoch = state.epoch - 1` of the receiver (every `Receive` in §2.5; `Ct2Sampled.Receive` computes it after transition (13)) | the epoch of the chain key is `msg.epoch - 1` of the received message; `States::recv` returns no epoch (`states.rs:52-55`) | The two agree for a message at the receiver's epoch, for transition (13), and on the send side. They differ for a delayed message from an earlier epoch: after transition (5) Alice is at `e + 1`, and a message of Bob's tagged `e` gives `e` in the spec and `e - 1` in the code. Bob's `sending_epoch` for it was `e - 1`, so the code satisfies §1.1 "Epoch agreement" and the §2.5 pseudocode does not. The spec contradicts itself here, and the code takes the §1.1 side. | Spec §1.1; Spec §2.5; src/lib.rs:299; src/lib.rs:462 |
| D8 | `ek-check-fips-order` | `ek_matches_header` (`incremental_mlkem768.rs:28-30`), called from `Ct1Sent::recv_ek` (`unchunked/send_ct.rs:160-169`) | §1.2.1 describes an ML-KEM encapsulation key as a 32-byte seed followed by the vector, and §1.2.1 and §2.5 check `SHA3-256(ek_seed ‖ ek_vector) = hek` | libcrux `validate_pk_bytes` hashes the FIPS 203 encoding `ek_vector ‖ ek_seed`, and also rejects wrong lengths and an `ek_vector` that is not a canonical encoding (`Fips203.Refinement.pk2Valid`) | FIPS 203 encodes `ek` as the vector followed by the seed, and ML-KEM encapsulation needs `H(ek)` of that encoding, which §1.2.1 calls "the hash of the full encapsulation key". So the spec's order most likely comes from a wrong description of the layout, and the code is the correct reading. The extra checks are a tightening, as in D2: a key that §2.5 accepts can be rejected. | Spec §1.2.1; Spec §2.5; src/incremental_mlkem768.rs:28-30; src/v1/unchunked/send_ct.rs:160-169 |

Decisions recorded for the eight rows. Each is a **project** decision taken so the
properties have one side to assert; none of them is a Signal ruling, and none of them
authorises a `src/` change:

| ID | Name | Decision | Status |
|----|------|----------|--------|
| D1 | `kdf-auth-salt` | The properties assert the code: KDF_AUTH is HKDF with salt = `[0u8; 32]` and IKM = `root_key ‖ update_key`, not the spec's salt = `root_key`, IKM = `update_key`. HKDF is not symmetric in its salt and its IKM, so the derived `root_key` and `mac_key` differ from the spec's and **a spec-conformant peer cannot interoperate** — this row and D6 are the two where adopting the code accepts a real interoperability cost rather than a bookkeeping one. Provisional and pending a Signal ruling; settling it needs either a code fix or a spec erratum, and Phase 1 does not speak for Signal on which. | Provisional (2026-09-15) |
| D2 | `future-epoch-error` | The properties assert the code: a message with `msg.epoch > state.epoch()` is `Err(EpochOutOfRange)` in every `recv` arm, except `Ct2Sampled` at exactly `epoch + 1`, which transitions to `KeysUnsampled(epoch + 1)` and ignores the payload. Provisional and pending a Signal ruling, not a finding that the tightening is right; settling it needs the spec to mandate strictness or the code to adopt the spec's no-op. | Provisional (2026-09-15) |
| D3 | `ct1ack-accepted` | The properties assert the code: `EkSentCt1Received.send` emits `Ct1Ack(true)` where the spec emits `None`, and `EkReceivedCt1Sampled.recv` accepts `Ct1Ack(true)` alongside `EkCt1Ack`; `Ct1Ack(false)` is never emitted. Provisional and pending a Signal ruling; settling it needs the spec to document the extra message handling or the code to drop it. | Provisional (2026-09-15) |
| D4 | `late-ek-chunk` | The properties assert the code: `Ct1Acknowledged.recv` also accepts `Ek` chunks, for out-of-order delivery, with encapsulation-key integrity still checked on completion (ek-integrity). Provisional and pending a Signal ruling; settling it needs the spec to document the extra accepted type or the code to drop it. | Provisional (2026-09-15) |
| D5 | `mac-failure-no-abort` | The properties assert the code: MAC failure returns `Err` — `Error::MacVerifyFailed` at the public API — and the library does not abort the session, so the caller keeps its previous serialized state and may retry. The obligations this puts on the caller are written out once, as the caller contract in **mac-failure, section 7**; this row does not restate it. Provisional and pending a Signal ruling, and the code remains weaker than §2.4 until then; settling it needs the written contract adopted, or the library to abort the session itself. | Provisional (2026-09-15) |
| D6 | `protocol-info-no-mac` | The properties assert the code: the two-component literal `Signal_PQCKA_V1_MLKEM768` at all five label sites, carrying a protocol identifier and a KEM representation and no MAC representation. §2.2 prescribes the component set — a protocol identifier, a string representation of KEM and a string representation of MAC — and leaves only the string representations to the implementer, so the omission is a deviation and not an implementer choice. This row and D1 are the two where adopting the code accepts a real interoperability cost rather than a bookkeeping one. Provisional and pending a Signal ruling; settling it needs either a code fix adding the MAC representation to the literal, or a spec erratum permitting a two-component literal. | Provisional (2026-09-16) |
| D7 | `receiving-epoch-from-message` | The properties assert the code: the epoch of the chain key for a received message is `msg.epoch - 1` of that message, which is the §1.1 property, and not the receiver's `state.epoch - 1` of the §2.5 pseudocode. Provisional and pending a Signal ruling; settling it needs a spec erratum that makes §2.5 return the message's epoch, or a statement that §1.1 holds only for in-order delivery. | Provisional (2026-11-02) |
| D8 | `ek-check-fips-order` | The properties assert the code: the `ek` check is libcrux `validate_pk_bytes`, which hashes `ek_vector ‖ ek_seed` (the FIPS 203 encoding) and checks the lengths and the canonical encoding of `ek_vector`. Provisional and pending a Signal ruling; settling it needs a spec erratum for the key layout and the hash order in §1.2.1 and §2.5, and a statement on whether the extra checks are part of the protocol. | Provisional (2026-11-02) |

Resolution for each is a decision, not a proof: D1 needs either a code fix
or a spec erratum; D2 needs the spec to mandate strictness or the code to
adopt the no-op; D3 and D4 need the spec to document the extra message
handling or the code to drop it; D5 needs the caller's contract written down;
D6 needs either a code fix adding the MAC representation or a spec erratum
permitting a two-component literal; D7 needs a spec erratum for `receiving_epoch` or a
restriction of §1.1 to in-order delivery; D8 needs a spec erratum for the key layout and the hash
order.
Those candidate resolutions stand, and are retained for the outward-facing note
to Signal (DEV-05, deferred). What has changed is that each row now carries a
provisional decision in the second table above: the properties assert the code as
implemented, which is a recorded project decision pending a Signal ruling and not a
finding that the code is right. If Signal rules otherwise, the affected property
statements — kdf-auth-inputs (D1), recv-epoch-dispatch, transition-refinement and structural-liveness (D2, D3, D4), mac-failure
(D5), kdf-labels (D6), epoch-agreement (D7), and kem-header-binding, ek-integrity and
transition-refinement (D8) — are restated, which is why each of them names its D-row
inline.

---

## 12. Index

| Name | Section | Status |
|------|---------|--------|
| session-key-agreement | 2 | Open (kem-roundtrip proved under the noise bound; needs kdf-ok-sites and a two-party statement) |
| kem-correctness | 3 | Proved (#844), under the K-PKE noise bound |
| kem-header-binding | 3 | Open, no longer an axiom; needs restating |
| add-epoch | 10 | Proved |
| send-key-gc | 10 | Open |
| key-history-alignment | 10 | Proved |
| key-history-get-after-add | 10 | Open |
| send-key-epoch-decreased | 10 | Proved |
| mac-verify-accepts-own | 7 | Proved |
| version-negotiation | 9 | Open |
| chain-direction-key | 10 | Proved |
| hkdf-output-lengths | 5 | Proved |
| epoch-uniqueness | 2 | Proved |
| epoch-agreement | 2 | Open |
| epoch-knowledge | 2 | Open; statement ACCEPTed (round 2) |
| kdf-ok-sites | 5 | Open |
| ek-integrity | 8 | Open |
| initial-states | 9 | Open; `init_a_spec`, `init_b_spec` proved, composition left |
| epoch-idx | 10 | Proved |
| recv-epoch-dispatch | 8 | Proved |
| auth-init | 7 | Proved |
| message-wire-format | 6 | Proved |
| epoch-zero-rejected | 6 | Proved (preamble check); underflow half Open |
| states-pb-roundtrip | 10 | Open as stated; round trip on `WellFormed` states proved on the models (#842) |
| reachable-states-pb-valid | 10 | Proved (#846) |
| chain-pb-roundtrip | 10 | Open (restated domain); proved on the functional models |
| mac-inputs | 7 | Proved |
| kdf-labels | 5 | Proved (labels); KDF_OK literal Open |
| kdf-auth-inputs | 5 | Proved |
| mac-failure | 7 | Open |
| kem-constants | 5 | Proved (support); three sizes rest on hand-written libcrux models (#816) |
| transition-refinement | 8 | braid-machine-refinement Proved (#781), with seeded runs (#830) and step totality (#847); the two halves Open |
| decoder-sizes | 8 | Open as a row; content proved inside `Refines` and `ShapeInv` |
| key-epoch | 8 | Proved, support lemmas of epoch-uniqueness |
| structural-liveness | 8 | Open; step totality and decoder completion on `main`, two-party model missing |
| chain-epoch-sync | 10 | Open; statement drafted, review pending |
| premature-ack-stall | 8 | Open; statement drafted, review pending |
| point-roundtrip | 4 | Proved |
| erasure-decode-any-n | 4 | Proved (#845), for SPQR's four message lengths |
| gf16-field-agreement | 4 | Proved |
| wire-not-injective | 6 | Proved |
| canonical-parse-injective | 6 | Open |
| api-epochs-consecutive | 2 | Open; no statement yet |
| message-keys-unique | 10 | Open; no statement yet |
| D1–D8 | 11 | Deviations; a provisional decision recorded per row, pending Signal |

---

## 13. Changes from the previous draft

Removed: PROP-4, PROP-7, PROP-8 (universally quantified HKDF collision-freeness
axioms are false for a fixed-length output and would make the environment
inconsistent); PROP-22b (restated the epoch dispatch, not epoch agreement);
the claim that PROP-9 covers §3.8; the deadlock justification for D3; PROP-41
as a `PROTOCOL_INFO` theorem (no such constant exists).

Restated: PROP-21 (two emitting arms, trace part separate), PROP-22 (both
epochs are `msg.epoch - 1`), PROP-10 (erasure is in `send_key`), PROP-40
(`ct = ct1 ‖ ct2`), PROP-43 (order of checks, where state is preserved),
PROP-3 (actual code interface), PROP-3b (byte layout from libcrux).

Added: PROP-45, PROP-47, PROP-48, PROP-49, PROP-50 for spec content that had
no property. Statuses refreshed against `main`: `lib.rs` is extracted; GF16
multiplication, Authenticator, KeyHistory, Message serialization and
`hkdf_to_vec` are proved; the state-machine theorems are on
`la/lean-v1-protocol-proofs` only.

Dropped on purpose: the source-tag taxonomy and evidence scale (each property
now names its spec section or code location directly), effort estimates and
phase plans, and the coverage percentages of the former
`SPQR_SPEC_COVERAGE.md`. The former `code-vs-spec.md`, `gaps-vs-spec.md` and
`gaps_impl_vs_spec_refined.md` are folded into sections 1 and 11; their
longer discussion is in git history.
