/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Markus Dablander
-/
module

public import SrcTranslated.Types
public import Spqr.Specs.V1.Chunked.SendEk.Serialize.KeysUnsampled.FunctionalModels
public import Spqr.Specs.V1.Chunked.SendEk.Serialize.KeysSampled.FunctionalModels
public import Spqr.Specs.V1.Chunked.SendEk.Serialize.HeaderSent.FunctionalModels
public import Spqr.Specs.V1.Chunked.SendEk.Serialize.Ct1Received.FunctionalModels
public import Spqr.Specs.V1.Chunked.SendEk.Serialize.EkSentCt1Received.FunctionalModels
public import Spqr.Specs.V1.Chunked.SendCt.Serialize.NoHeaderReceived.FunctionalModels
public import Spqr.Specs.V1.Chunked.SendCt.Serialize.HeaderReceived.FunctionalModels
public import Spqr.Specs.V1.Chunked.SendCt.Serialize.Ct1Sampled.FunctionalModels
public import Spqr.Specs.V1.Chunked.SendCt.Serialize.EkReceivedCt1Sampled.FunctionalModels
public import Spqr.Specs.V1.Chunked.SendCt.Serialize.Ct1Acknowledged.FunctionalModels
public import Spqr.Specs.V1.Chunked.SendCt.Serialize.Ct2Sampled.FunctionalModels

/-!
# Functional models of `spqr::v1::chunked::states::serialize::States::{into_pb, from_pb}`

Pure, total Lean functions stating what the two Rust serializers compute, written against the
translated data types only, together with the well-formedness and canonicity predicates and the
round-trip laws relating them. The spec theorems in `IntoPb.lean` and `FromPb.lean` pin the
extracted, monadic functions to these models. The wrapped chunked state of each of the eleven
variants is handled by calling its own functional models, `<Variant>.FunctionalModels`.

Several protobuf states can decode to the same in-memory state, because decoding the wrapped state
is lenient for six of the eleven variants: `HeaderSent`, `EkSentCt1Received`, `NoHeaderReceived`,
`HeaderReceived`, `Ct1Sampled` and `Ct1Acknowledged` (see their `FunctionalModels`). Encoding that
state gives back only one of them, and `Canonical` holds for exactly that one.

The round-trip laws are four separate theorems. The RT1 laws start from an in-memory state and the
RT2 laws from a protobuf state. Each `a` law says where one model sends its inputs, and each `b` law
describes a round trip.

• `canonical_intoPb` (RT1a): every well-formed in-memory state encodes to a canonical protobuf
  state.

• `roundtrip_fromPb_intoPb` (RT1b): every well-formed in-memory state survives encoding followed by
  decoding unchanged.

• `wellFormed_of_fromPb` (RT2a): every protobuf state the decoder successfully decodes yields a
  well-formed in-memory state.

• `roundtrip_intoPb_fromPb` (RT2b): every canonical protobuf state survives decoding followed by
  encoding unchanged.

Together, RT1a and RT2a say that `intoPb` sends well-formed in-memory states to canonical protobuf
states and that `fromPb` sends every protobuf state it decodes to a well-formed in-memory state.
RT1b and RT2b say that `fromPb ∘ intoPb` is the identity on the well-formed in-memory states and
that `intoPb ∘ fromPb` is the identity on the canonical protobuf states.

**So `intoPb` and `fromPb` restrict to mutually inverse bijections between the well-formed in-memory
states and the canonical protobuf states.**

Moreover, `WellFormed` and `Canonical` characterise exactly the states that survive their respective
round trips: every in-memory state that survives is well-formed by RT2a, and every protobuf state
that survives is canonical by RT2a and RT1a.

**Source**: spqr/src/v1/chunked/states/serialize.rs
-/

@[expose] public section

open Aeneas.Std spqr.proto.pq_ratchet
open spqr.v1.chunked.send_ek.serialize spqr.v1.chunked.send_ct.serialize
namespace spqr.v1.chunked.states.serialize.States.FunctionalModels

/-- **Functional model of `spqr::v1::chunked::states::serialize::States::into_pb`**
• A pure, total, human-readable function on the translated data types.
• Keeps the variant, delegates to `<Variant>.FunctionalModels.intoPb` for the wrapped chunked state,
  and wraps the result in `some`.
-/
def intoPb (x : States) : V1State :=
  { inner_state := some (match x with
      | .KeysUnsampled state => .KeysUnsampled (KeysUnsampled.FunctionalModels.intoPb state)
      | .KeysSampled state => .KeysSampled (KeysSampled.FunctionalModels.intoPb state)
      | .HeaderSent state => .HeaderSent (HeaderSent.FunctionalModels.intoPb state)
      | .Ct1Received state => .Ct1Received (Ct1Received.FunctionalModels.intoPb state)
      | .EkSentCt1Received state =>
        .EkSentCt1Received (EkSentCt1Received.FunctionalModels.intoPb state)
      | .NoHeaderReceived state =>
        .NoHeaderReceived (NoHeaderReceived.FunctionalModels.intoPb state)
      | .HeaderReceived state => .HeaderReceived (HeaderReceived.FunctionalModels.intoPb state)
      | .Ct1Sampled state => .Ct1Sampled (Ct1Sampled.FunctionalModels.intoPb state)
      | .EkReceivedCt1Sampled state =>
        .EkReceivedCt1Sampled (EkReceivedCt1Sampled.FunctionalModels.intoPb state)
      | .Ct1Acknowledged state => .Ct1Acknowledged (Ct1Acknowledged.FunctionalModels.intoPb state)
      | .Ct2Sampled state => .Ct2Sampled (Ct2Sampled.FunctionalModels.intoPb state)) }

/-- **Functional model of `spqr::v1::chunked::states::serialize::States::from_pb`**
• A pure, total, human-readable function on the translated data types.
• Keeps the variant and delegates to `<Variant>.FunctionalModels.fromPb` for the wrapped protobuf
  state; an error of that model (`Error.MsgDecode` or `Error.StateDecode`) is passed on unchanged.
• An absent `inner_state` is `Error.StateDecode`.
-/
def fromPb (pb : V1State) : core.result.Result States Error :=
  match pb.inner_state with
  | some (.KeysUnsampled state) =>
    match KeysUnsampled.FunctionalModels.fromPb state with
    | .Ok x => .Ok (.KeysUnsampled x)
    | .Err e => .Err e
  | some (.KeysSampled state) =>
    match KeysSampled.FunctionalModels.fromPb state with
    | .Ok x => .Ok (.KeysSampled x)
    | .Err e => .Err e
  | some (.HeaderSent state) =>
    match HeaderSent.FunctionalModels.fromPb state with
    | .Ok x => .Ok (.HeaderSent x)
    | .Err e => .Err e
  | some (.Ct1Received state) =>
    match Ct1Received.FunctionalModels.fromPb state with
    | .Ok x => .Ok (.Ct1Received x)
    | .Err e => .Err e
  | some (.EkSentCt1Received state) =>
    match EkSentCt1Received.FunctionalModels.fromPb state with
    | .Ok x => .Ok (.EkSentCt1Received x)
    | .Err e => .Err e
  | some (.NoHeaderReceived state) =>
    match NoHeaderReceived.FunctionalModels.fromPb state with
    | .Ok x => .Ok (.NoHeaderReceived x)
    | .Err e => .Err e
  | some (.HeaderReceived state) =>
    match HeaderReceived.FunctionalModels.fromPb state with
    | .Ok x => .Ok (.HeaderReceived x)
    | .Err e => .Err e
  | some (.Ct1Sampled state) =>
    match Ct1Sampled.FunctionalModels.fromPb state with
    | .Ok x => .Ok (.Ct1Sampled x)
    | .Err e => .Err e
  | some (.EkReceivedCt1Sampled state) =>
    match EkReceivedCt1Sampled.FunctionalModels.fromPb state with
    | .Ok x => .Ok (.EkReceivedCt1Sampled x)
    | .Err e => .Err e
  | some (.Ct1Acknowledged state) =>
    match Ct1Acknowledged.FunctionalModels.fromPb state with
    | .Ok x => .Ok (.Ct1Acknowledged x)
    | .Err e => .Err e
  | some (.Ct2Sampled state) =>
    match Ct2Sampled.FunctionalModels.fromPb state with
    | .Ok x => .Ok (.Ct2Sampled x)
    | .Err e => .Err e
  | none => .Err Error.StateDecode

/-- **Well-formedness predicate for `spqr::v1::chunked::states::States`**
• The in-memory states that survive a round trip: the wrapped state must be well-formed as a chunked
  state of its variant, by `<Variant>.FunctionalModels.WellFormed`; the chunked `KeysUnsampled` is
  unconditional.
• `States` carries no refine annotation of its own, so each of the other ten arms is exactly the
  wrapped state's own `WellFormed` predicate.
-/
def WellFormed (x : States) : Prop :=
  match x with
  | .KeysUnsampled _ => True
  | .KeysSampled state => KeysSampled.FunctionalModels.WellFormed state
  | .HeaderSent state => HeaderSent.FunctionalModels.WellFormed state
  | .Ct1Received state => Ct1Received.FunctionalModels.WellFormed state
  | .EkSentCt1Received state => EkSentCt1Received.FunctionalModels.WellFormed state
  | .NoHeaderReceived state => NoHeaderReceived.FunctionalModels.WellFormed state
  | .HeaderReceived state => HeaderReceived.FunctionalModels.WellFormed state
  | .Ct1Sampled state => Ct1Sampled.FunctionalModels.WellFormed state
  | .EkReceivedCt1Sampled state => EkReceivedCt1Sampled.FunctionalModels.WellFormed state
  | .Ct1Acknowledged state => Ct1Acknowledged.FunctionalModels.WellFormed state
  | .Ct2Sampled state => Ct2Sampled.FunctionalModels.WellFormed state

/-- **Canonicity predicate for `spqr::v1::chunked::states::States`**
• The protobuf states that survive a round trip, that is, the encodings of well-formed states: among
  the protobuf states that decode to the same in-memory state, the one that encoding produces.
• `fromPb` decodes the state successfully (implicit requirement).
• If the wrapped state belongs to one of the six lenient variants, it satisfies that variant's own
  `Canonical` predicate: among the protobuf states of that variant that decode to the same in-memory
  state, it is the one that encoding produces. The five strict variants need nothing beyond
  decoding.
-/
def Canonical (pb : V1State) : Prop :=
  (∃ x, fromPb pb = .Ok x) ∧
    match pb.inner_state with
    | some (.HeaderSent state) => HeaderSent.FunctionalModels.Canonical state
    | some (.EkSentCt1Received state) => EkSentCt1Received.FunctionalModels.Canonical state
    | some (.NoHeaderReceived state) => NoHeaderReceived.FunctionalModels.Canonical state
    | some (.HeaderReceived state) => HeaderReceived.FunctionalModels.Canonical state
    | some (.Ct1Sampled state) => Ct1Sampled.FunctionalModels.Canonical state
    | some (.Ct1Acknowledged state) => Ct1Acknowledged.FunctionalModels.Canonical state
    | _ => True

/-- **Round trip `fromPb ∘ intoPb` (RT1b) for
`spqr::v1::chunked::states::serialize::States`**
• Every well-formed in-memory state survives encoding followed by decoding unchanged. -/
@[simp]
theorem roundtrip_fromPb_intoPb (x : States) (h : WellFormed x) :
    fromPb (intoPb x) = .Ok x := by
  rcases x with s | s | s | s | s | s | s | s | s | s | s
  · simp only [fromPb, intoPb, KeysUnsampled.FunctionalModels.roundtrip_fromPb_intoPb s]
  · simp only [fromPb, intoPb, KeysSampled.FunctionalModels.roundtrip_fromPb_intoPb s h]
  · simp only [fromPb, intoPb, HeaderSent.FunctionalModels.roundtrip_fromPb_intoPb s h]
  · simp only [fromPb, intoPb, Ct1Received.FunctionalModels.roundtrip_fromPb_intoPb s h]
  · simp only [fromPb, intoPb, EkSentCt1Received.FunctionalModels.roundtrip_fromPb_intoPb s h]
  · simp only [fromPb, intoPb, NoHeaderReceived.FunctionalModels.roundtrip_fromPb_intoPb s h]
  · simp only [fromPb, intoPb, HeaderReceived.FunctionalModels.roundtrip_fromPb_intoPb s h]
  · simp only [fromPb, intoPb, Ct1Sampled.FunctionalModels.roundtrip_fromPb_intoPb s h]
  · simp only [fromPb, intoPb, EkReceivedCt1Sampled.FunctionalModels.roundtrip_fromPb_intoPb s h]
  · simp only [fromPb, intoPb, Ct1Acknowledged.FunctionalModels.roundtrip_fromPb_intoPb s h]
  · simp only [fromPb, intoPb, Ct2Sampled.FunctionalModels.roundtrip_fromPb_intoPb s h]

/-- **Encoded well-formed in-memory states yield canonical protobuf states (RT1a) for
`spqr::v1::chunked::states::serialize::States`**
• Every well-formed in-memory state encodes to a canonical protobuf state. -/
theorem canonical_intoPb (x : States) (h : WellFormed x) : Canonical (intoPb x) := by
  refine ⟨⟨x, roundtrip_fromPb_intoPb x h⟩, ?_⟩
  rcases x with s | s | s | s | s | s | s | s | s | s | s
  · trivial
  · trivial
  · exact HeaderSent.FunctionalModels.canonical_intoPb s h
  · trivial
  · exact EkSentCt1Received.FunctionalModels.canonical_intoPb s h
  · exact NoHeaderReceived.FunctionalModels.canonical_intoPb s h
  · exact HeaderReceived.FunctionalModels.canonical_intoPb s h
  · exact Ct1Sampled.FunctionalModels.canonical_intoPb s h
  · trivial
  · exact Ct1Acknowledged.FunctionalModels.canonical_intoPb s h
  · trivial

/-- **Successfully decoded protobuf input states yield well-formed in-memory states (RT2a) for
`spqr::v1::chunked::states::serialize::States`**
• Every in-memory state the decoder successfully produces satisfies `WellFormed`. -/
theorem wellFormed_of_fromPb (pb : V1State) (x : States)
    (h : fromPb pb = .Ok x) : WellFormed x := by
  revert h
  rcases pb with ⟨_ | (p | p | p | p | p | p | p | p | p | p | p)⟩ <;> dsimp only [fromPb]
  · rintro ⟨⟩
  · rcases KeysUnsampled.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    trivial
  · rcases hy : KeysSampled.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    exact KeysSampled.FunctionalModels.wellFormed_of_fromPb p y hy
  · rcases hy : HeaderSent.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    exact HeaderSent.FunctionalModels.wellFormed_of_fromPb p y hy
  · rcases hy : Ct1Received.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    exact Ct1Received.FunctionalModels.wellFormed_of_fromPb p y hy
  · rcases hy : EkSentCt1Received.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    exact EkSentCt1Received.FunctionalModels.wellFormed_of_fromPb p y hy
  · rcases hy : NoHeaderReceived.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    exact NoHeaderReceived.FunctionalModels.wellFormed_of_fromPb p y hy
  · rcases hy : HeaderReceived.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    exact HeaderReceived.FunctionalModels.wellFormed_of_fromPb p y hy
  · rcases hy : Ct1Sampled.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    exact Ct1Sampled.FunctionalModels.wellFormed_of_fromPb p y hy
  · rcases hy : EkReceivedCt1Sampled.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    exact EkReceivedCt1Sampled.FunctionalModels.wellFormed_of_fromPb p y hy
  · rcases hy : Ct1Acknowledged.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    exact Ct1Acknowledged.FunctionalModels.wellFormed_of_fromPb p y hy
  · rcases hy : Ct2Sampled.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    exact Ct2Sampled.FunctionalModels.wellFormed_of_fromPb p y hy

/-- **Round trip `intoPb ∘ fromPb` (RT2b) for
`spqr::v1::chunked::states::serialize::States`**
• Every canonical protobuf state survives decoding followed by encoding unchanged. -/
theorem roundtrip_intoPb_fromPb (pb : V1State) (h : Canonical pb) :
    ∃ x, fromPb pb = .Ok x ∧ intoPb x = pb := by
  obtain ⟨⟨x, hx⟩, hc⟩ := h
  refine ⟨x, hx, ?_⟩
  revert hx
  rcases pb with ⟨_ | (p | p | p | p | p | p | p | p | p | p | p)⟩ <;> dsimp only [fromPb]
  · rintro ⟨⟩
  · rcases hy : KeysUnsampled.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    simp only [intoPb, KeysUnsampled.FunctionalModels.roundtrip_intoPb_fromPb p y hy]
  · rcases hy : KeysSampled.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    simp only [intoPb, KeysSampled.FunctionalModels.roundtrip_intoPb_fromPb p y hy]
  · obtain ⟨y, hy, hyp⟩ := HeaderSent.FunctionalModels.roundtrip_intoPb_fromPb p hc
    rewrite [hy]
    rintro ⟨⟩
    simp only [intoPb, hyp]
  · rcases hy : Ct1Received.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    simp only [intoPb, Ct1Received.FunctionalModels.roundtrip_intoPb_fromPb p y hy]
  · obtain ⟨y, hy, hyp⟩ := EkSentCt1Received.FunctionalModels.roundtrip_intoPb_fromPb p hc
    rewrite [hy]
    rintro ⟨⟩
    simp only [intoPb, hyp]
  · obtain ⟨y, hy, hyp⟩ := NoHeaderReceived.FunctionalModels.roundtrip_intoPb_fromPb p hc
    rewrite [hy]
    rintro ⟨⟩
    simp only [intoPb, hyp]
  · obtain ⟨y, hy, hyp⟩ := HeaderReceived.FunctionalModels.roundtrip_intoPb_fromPb p hc
    rewrite [hy]
    rintro ⟨⟩
    simp only [intoPb, hyp]
  · obtain ⟨y, hy, hyp⟩ := Ct1Sampled.FunctionalModels.roundtrip_intoPb_fromPb p hc
    rewrite [hy]
    rintro ⟨⟩
    simp only [intoPb, hyp]
  · rcases hy : EkReceivedCt1Sampled.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    simp only [intoPb, EkReceivedCt1Sampled.FunctionalModels.roundtrip_intoPb_fromPb p y hy]
  · obtain ⟨y, hy, hyp⟩ := Ct1Acknowledged.FunctionalModels.roundtrip_intoPb_fromPb p hc
    rewrite [hy]
    rintro ⟨⟩
    simp only [intoPb, hyp]
  · rcases hy : Ct2Sampled.FunctionalModels.fromPb p with y | _ <;> rintro ⟨⟩
    simp only [intoPb, Ct2Sampled.FunctionalModels.roundtrip_intoPb_fromPb p y hy]

end spqr.v1.chunked.states.serialize.States.FunctionalModels
