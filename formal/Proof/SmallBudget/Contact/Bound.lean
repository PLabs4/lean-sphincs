module

public import Proof.SmallBudget.Contact.Signing

@[expose] public section

/-! The event A4 of the contact potential against a completed table, and its final value (`finalA4`), which
storing a fresh answer does not lower. The contact bound is in `Proof/Own/ContactBound.lean`
(`D = digestBits`, 144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open HiddenReveal PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


/-! ### The event -/

/-- Two recorded FORS contacts at different leaves of one index, against a completed table. -/
def RecordedPairA (K : Ctx) (T : Coordinate → Digest) (s : State) : Prop :=
  ∃ f g : FIn, f.Rel g ∧ K.FCT T s f ∧ Ctx.Recd s f ∧ K.FCT T s g ∧ Ctx.Recd s g

/-- The event of A4 against a completed table: a recorded contact at a revealed secret, a near cover with a
recorded contact at a leaf whose sibling's secret was revealed, or two related recorded contacts. -/
def A4ev (K : Ctx) (root : Digest) (T : Coordinate → Digest) (s : State) (outcome : Outcome)
    (R : List Coordinate) : Prop :=
  (∃ index κ leaf, Coordinate.fors index κ leaf 0 ∈ R ∧ RecordedContactAt s T K index κ leaf) ∨
  ForsNearRecorded s T K root outcome R ∨
  RecordedPairA K T s

/-- The final value of A4: the chance of a valid transcript and the event over the completion. -/
noncomputable def finalA4 (K : Ctx) (root : Digest) : FinalF := fun o R s =>
  o.elim 0 fun outcome =>
    Pr{let T ← completion s.known}[SigningTranscript.Valid outcome.2.1 ∧ A4ev K root T s outcome R]

theorem finalA4_le_one (K : Ctx) (root : Digest) (o : Option HiddenBridge.Outcome) (R : List Coordinate)
    (s : State) : finalA4 K root o R s ≤ 1 := by
  unfold finalA4
  cases o with
  | none => exact zero_le_one
  | some outcome =>
      rw [Option.elim_some]
      exact prEvent_le_one _

theorem cachedDigest_mono {s s' : State} (hext : Extends s s') {parameter : PublicParameter}
    {root : Digest} {message : Message} {randomness : Randomness} {digest : MessageDigest}
    (h : cachedDigest s.cache parameter root message randomness = some digest) :
    cachedDigest s'.cache parameter root message randomness = some digest := by
  unfold cachedDigest at h ⊢
  cases h0 : Completeness.allSome (α := fun _ => HashOutput) fun call : DigestCall =>
      s.cache (messageDigestInput parameter root message randomness) with
  | none =>
      rw [h0] at h
      cases h
  | some w =>
      rw [h0] at h
      rw [allSome_of_eq _ w fun call => hext.1 _ _ (allSome_some h0 call)]
      exact h

theorem a4ev_store (K : Ctx) (root : Digest) (T : Coordinate → Digest) (s : State) (outcome : Outcome)
    (R : List Coordinate) (x : HashInput) (u : HashOutput) (hx : s.cache x = none)
    (h : A4ev K root T s outcome R) : A4ev K root T (s.store x u) outcome R := by
  have hext := extends_store s x u hx
  have hrec : ∀ index κ leaf, RecordedContactAt s T K index κ leaf →
      RecordedContactAt (s.store x u) T K index κ leaf := by
    rintro index κ leaf ⟨v, ⟨w, ⟨hc, hi⟩, ht⟩, hr⟩
    exact ⟨v, ⟨w, ⟨hext.1 _ _ hc, hi⟩, ht⟩, hext.2.2 _ hr⟩
  have hfct : ∀ f, K.FCT T s f → K.FCT T (s.store x u) f := fun f ⟨w, ⟨hc, hi⟩, ht⟩ =>
    ⟨w, ⟨hext.1 _ _ hc, hi⟩, ht⟩
  rcases h with ⟨index, κ, leaf, hmem, hc⟩ | ⟨hvalid, digest, hdig, hland, hunsigned, κ, hc, hsib, hcov⟩ |
      ⟨f, g, hrel, hf, hrf, hg, hrg⟩
  · exact Or.inl ⟨index, κ, leaf, hmem, hrec _ _ _ hc⟩
  · exact Or.inr (Or.inl ⟨hvalid, digest, cachedDigest_mono hext hdig, hland, hunsigned, κ, hrec _ _ _ hc, hsib,
      hcov⟩)
  · exact Or.inr (Or.inr ⟨f, g, hrel, hfct f hf, hext.2.2 _ hrf, hfct g hg, hext.2.2 _ hrg⟩)

theorem finalA4_store (K : Ctx) (root : Digest) (o : Option HiddenBridge.Outcome) (R : List Coordinate)
    (s : State) (x : HashInput) (u : HashOutput) (hx : s.cache x = none) :
    finalA4 K root o R s ≤ finalA4 K root o R (s.store x u) := by
  unfold finalA4
  cases o with
  | none => exact le_rfl
  | some outcome =>
      simp only [Option.elim]
      exact prEvent_mono_of_support _ _ _ fun T _ h => ⟨h.1, a4ev_store K root T s outcome R x u hx h.2⟩

end leanSphincs.Security.ForsPotential

