module

public import Model.SufCma
public import Model.Correctness
public import Proof.Spec.Eager
public import Proof.Transfer.Rerun

@[expose] public section

/-! Two schemes that compute the same values in two encodings, under every fixed permutation, have
the same security and correctness in the model (`Encoding.stronglyUnforgeable`, `Encoding.correct`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Model

open Transfer

variable {Seed PK SK Req Resp F Seed' PK' SK' Req' Resp' F' : Type}

/-! ## Under a fixed permutation -/

/-- Coins drawn in the model, under a fixed permutation, are coins. -/
theorem simulateQ_permutationImpl_liftM {α : Type} (σ : Equiv.Perm KeccakState) (p : ProbComp α) :
    simulateQ (permutationImpl σ) (liftM p : OracleComp RandomPermutationOracles α) = p := by
  change simulateQ (permutationImpl σ) (OracleComp.liftComp p RandomPermutationOracles) = p
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
    rw [OracleComp.liftComp_bind, OracleComp.liftComp_query]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
    change simulateQ (permutationImpl σ) (liftM (RandomPermutationOracles.query (.inl n)) >>= fun u ↦
      OracleComp.liftComp (k u) RandomPermutationOracles) = _
    rw [simulateQ_bind, simulateQ_spec_query]
    simp only [ih]
    rfl

/-! ## The signing phase of the game -/

/-- The signing phase: the adversary's queries answered by the model's oracles and by the signer,
each request and answer logged. -/
abbrev phase {α : Type} (sign : Req → OracleComp RandomPermutationOracles Resp)
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    OracleComp RandomPermutationOracles (α × QueryLog (Req →ₒ Resp)) :=
  (simulateQ
    (QueryImpl.ofLift RandomPermutationOracles
      (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles)) +
    QueryImpl.withLogging (spec := Req →ₒ Resp) sign) oa).run

theorem phase_pure {α : Type} (sign : Req → OracleComp RandomPermutationOracles Resp) (a : α) :
    phase sign (pure a) = pure (a, []) := by
  simp [phase]

theorem phase_query_bind_inl {α : Type} (sign : Req → OracleComp RandomPermutationOracles Resp)
    (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    phase sign (liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl t)) >>= k) =
      liftM (RandomPermutationOracles.query t) >>= fun u ↦ phase sign (k u) := by
  have h : (liftM (RandomPermutationOracles.query t) :
      WriterT (QueryLog (Req →ₒ Resp)) (OracleComp RandomPermutationOracles) _).run =
      (fun u ↦ (u, [])) <$> (liftM (RandomPermutationOracles.query t) :
        OracleComp RandomPermutationOracles _) := rfl
  simp [phase, h]

theorem phase_query_bind_inr {α : Type} (sign : Req → OracleComp RandomPermutationOracles Resp)
    (r : Req) (k : Resp → OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    phase sign (liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inr r)) >>= k) =
      sign r >>= fun u ↦ (fun z ↦ (z.1, (⟨r, u⟩ : (_ : Req) × Resp) :: z.2)) <$> phase sign (k u) := by
  simp [phase]

theorem phase_map {α β : Type} (sign : Req → OracleComp RandomPermutationOracles Resp) (f : α → β)
    (oa : OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) α) :
    phase sign (f <$> oa) = (fun z ↦ (f z.1, z.2)) <$> phase sign oa := by
  simp [phase]

/-! ## The reduction's translation of queries -/

/-- An adversary's queries in one encoding as queries in the other: coins and the permutation as they
are, a signing request decoded and its answer encoded. -/
def translate (request : Req' → Req) (response : Resp → Resp') :
    QueryImpl (RandomPermutationOracles + (Req' →ₒ Resp'))
      (OracleComp (RandomPermutationOracles + (Req →ₒ Resp)))
  | .inl t => liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl t))
  | .inr m => response <$> liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inr (request m)))

theorem translate_adversaryPermutationCost (request : Req' → Req) (response : Resp → Resp')
    (t : (RandomPermutationOracles + (Req' →ₒ Resp')).Domain) :
    QueryCostAtMost (translate request response t) adversaryPermutationCost
      (adversaryPermutationCost t) := by
  rcases t with t | m
  · exact isWeightBound_query _ _
  · exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [adversaryPermutationCost]))

theorem translate_signingRequestCost (request : Req' → Req) (response : Resp → Resp')
    (t : (RandomPermutationOracles + (Req' →ₒ Resp')).Domain) :
    QueryCostAtMost (translate request response t) signingRequestCost (signingRequestCost t) := by
  rcases t with t | m
  · exact isWeightBound_query _ _
  · exact isWeightBound_map _ ((isWeightBound_query _ _).mono (by simp [signingRequestCost]))

/-- Under a fixed permutation, with signers that return the same values in the two encodings, an
event of the signing phase in one encoding implies the corresponding event of the translated
adversary's phase in the other. -/
theorem prEvent_phase_translate_le (σ : Equiv.Perm KeccakState) (request : Req' → Req)
    (response : Resp → Resp') (signOld : Req → OracleComp RandomPermutationOracles Resp)
    (signNew : Req' → OracleComp RandomPermutationOracles Resp') (value : Req → Resp)
    (hOld : ∀ m, simulateQ (permutationImpl σ) (signOld m) = pure (value m))
    (hNew : ∀ m, simulateQ (permutationImpl σ) (signNew m) = pure (response (value (request m))))
    {α : Type} (oa : OracleComp (RandomPermutationOracles + (Req' →ₒ Resp')) α) :
    ∀ (P : α → QueryLog (Req' →ₒ Resp') → Prop) (Q : α → QueryLog (Req →ₒ Resp) → Prop),
      (∀ a (L : List (Req' × Resp)), P a (L.map fun e ↦ ⟨e.1, response e.2⟩) →
        Q a (L.map fun e ↦ ⟨request e.1, e.2⟩)) →
      Pr{let z ← simulateQ (permutationImpl σ) (phase signNew oa)}[P z.1 z.2] ≤
        Pr{let z ← simulateQ (permutationImpl σ)
                (phase signOld (simulateQ (translate request response) oa))}[Q z.1 z.2] := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro P Q h
    simp only [simulateQ_pure, phase_pure]
    by_cases hP : P a []
    · have hQ : Q a [] := h a [] hP
      simp [hP, hQ]
    · simp [hP]
  | query_bind t k ih =>
    intro P Q h
    rcases t with t | m
    · have hR : simulateQ (translate request response)
          (liftM ((RandomPermutationOracles + (Req' →ₒ Resp')).query (.inl t)) >>= k) =
          liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inl t)) >>= fun u ↦
            simulateQ (translate request response) (k u) := by
        rw [simulateQ_bind, simulateQ_spec_query]
        rfl
      rw [hR, phase_query_bind_inl, phase_query_bind_inl, simulateQ_bind, simulateQ_bind]
      exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun u ↦ ih u P Q h
    · have hR : simulateQ (translate request response)
          (liftM ((RandomPermutationOracles + (Req' →ₒ Resp')).query (.inr m)) >>= k) =
          liftM ((RandomPermutationOracles + (Req →ₒ Resp)).query (.inr (request m))) >>= fun u ↦
            simulateQ (translate request response) (k (response u)) := by
        rw [simulateQ_bind, simulateQ_spec_query]
        simp [translate]
      rw [hR, phase_query_bind_inr, phase_query_bind_inr, simulateQ_bind, simulateQ_bind, hOld, hNew,
        pure_bind, pure_bind, simulateQ_map, simulateQ_map, prEvent_map, prEvent_map]
      exact ih (response (value (request m)))
        (fun a w ↦ P a ((⟨m, response (value (request m))⟩ : (_ : Req') × Resp') :: w))
        (fun a w ↦ Q a ((⟨request m, value (request m)⟩ : (_ : Req) × Resp) :: w))
        fun a L hP ↦ h a ((m, value (request m)) :: L) hP

/-! ## Two encodings of one scheme -/

/-- `new` is `old` in another encoding: under every fixed permutation the algorithms of both return
values, and those of `new` are the encodings of those of `old`. -/
structure Encoding (old : SignatureScheme Seed PK SK Req Resp F)
    (new : SignatureScheme Seed' PK' SK' Req' Resp' F') where
  seed : Seed' → Seed
  publicKey : PK → PK'
  request : Req' → Req
  response : Resp → Resp'
  forgery : F' → F
  seed_uniform : seed <$> new.sampleSeed =ᵈ old.sampleSeed
  keysOld : Equiv.Perm KeccakState → Seed → PK × SK
  signOld : Equiv.Perm KeccakState → SK → Req → Resp
  verifyOld : Equiv.Perm KeccakState → PK → F → Bool
  keysNew : Equiv.Perm KeccakState → Seed' → PK' × SK'
  signNew : Equiv.Perm KeccakState → SK' → Req' → Resp'
  verifyNew : Equiv.Perm KeccakState → PK' → F' → Bool
  keysOld_eq : ∀ σ s, simulateQ (permutationImpl σ) (old.generateKeys s) = pure (keysOld σ s)
  signOld_eq : ∀ σ sk m, simulateQ (permutationImpl σ) (old.sign sk m) = pure (signOld σ sk m)
  verifyOld_eq : ∀ σ pk f, simulateQ (permutationImpl σ) (old.verify pk f) = pure (verifyOld σ pk f)
  keysNew_eq : ∀ σ s, simulateQ (permutationImpl σ) (new.generateKeys s) = pure (keysNew σ s)
  signNew_eq : ∀ σ sk m, simulateQ (permutationImpl σ) (new.sign sk m) = pure (signNew σ sk m)
  verifyNew_eq : ∀ σ pk f, simulateQ (permutationImpl σ) (new.verify pk f) = pure (verifyNew σ pk f)
  publicKey_eq : ∀ σ s, (keysNew σ s).1 = publicKey (keysOld σ (seed s)).1
  sign_eq : ∀ σ s m,
    signNew σ (keysNew σ s).2 m = response (signOld σ (keysOld σ (seed s)).2 (request m))

variable {old : SignatureScheme Seed PK SK Req Resp F}
  {new : SignatureScheme Seed' PK' SK' Req' Resp' F'}

/-- The adversary against `old` that runs an adversary against `new`. -/
def Encoding.adversary (e : Encoding old new)
    (adversary : PK' → OracleComp (RandomPermutationOracles + (Req' →ₒ Resp')) F') (pk : PK) :
    OracleComp (RandomPermutationOracles + (Req →ₒ Resp)) F :=
  e.forgery <$> simulateQ (translate e.request e.response) (adversary (e.publicKey pk))

/-- Security carries over when a forgery that wins in `new` decodes to one that wins in `old`. -/
theorem Encoding.stronglyUnforgeable (e : Encoding old new)
    (hwin : ∀ σ pk (f : F') (L : List (Req' × Resp)), e.verifyNew σ (e.publicKey pk) f = true →
      new.winningCondition (L.map fun x ↦ ⟨x.1, e.response x.2⟩) f = true →
      e.verifyOld σ pk (e.forgery f) = true ∧
        old.winningCondition (L.map fun x ↦ ⟨e.request x.1, x.2⟩) (e.forgery f) = true)
    {maxSignings slack securityBits : ℕ}
    (h : StronglyUnforgeable old maxSignings slack securityBits) :
    StronglyUnforgeable new maxSignings slack securityBits := by
  intro q adversary hq hn
  refine le_trans ?_ (h q (e.adversary adversary)
    (fun pk ↦ isWeightBound_map _ (isWeightBound_simulateQ _ _ _
      (translate_adversaryPermutationCost e.request e.response) (hq _)))
    (fun pk ↦ isWeightBound_map _ (isWeightBound_simulateQ _ _ _
      (translate_signingRequestCost e.request e.response) (hn _))))
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  let N : Seed' → ProbComp Bool := fun s ↦
    (fun z : F' × QueryLog (Req' →ₒ Resp') ↦
      new.winningCondition z.2 z.1 && e.verifyNew σ (e.keysNew σ s).1 z.1) <$>
      simulateQ (permutationImpl σ)
        (phase (new.sign (e.keysNew σ s).2) (adversary (e.keysNew σ s).1))
  let O : Seed → ProbComp Bool := fun s ↦
    (fun z : F × QueryLog (Req →ₒ Resp) ↦
      old.winningCondition z.2 z.1 && e.verifyOld σ (e.keysOld σ s).1 z.1) <$>
      simulateQ (permutationImpl σ)
        (phase (old.sign (e.keysOld σ s).2) (e.adversary adversary (e.keysOld σ s).1))
  have hN : simulateQ (permutationImpl σ) (forgeryGame new adversary) = new.sampleSeed >>= N := by
    simp only [forgeryGame, simulateQ_bind, simulateQ_map, simulateQ_permutationImpl_liftM,
      e.keysNew_eq, e.verifyNew_eq, pure_bind, map_pure, bind_pure_comp, N]
  have hO : simulateQ (permutationImpl σ) (forgeryGame old (e.adversary adversary)) =
      old.sampleSeed >>= O := by
    simp only [forgeryGame, simulateQ_bind, simulateQ_map, simulateQ_permutationImpl_liftM,
      e.keysOld_eq, e.verifyOld_eq, pure_bind, map_pure, bind_pure_comp, O]
  rw [hN, hO]
  have hstep : ∀ s, Pr{let b ← N s}[b = true] ≤ Pr{let b ← O (e.seed s)}[b = true] := by
    intro s
    simp only [N, O]
    rw [Encoding.adversary, phase_map, simulateQ_map, prEvent_map, prEvent_map, prEvent_map,
      e.publicKey_eq]
    exact prEvent_phase_translate_le σ e.request e.response (old.sign (e.keysOld σ (e.seed s)).2)
      (new.sign (e.keysNew σ s).2) (e.signOld σ (e.keysOld σ (e.seed s)).2)
      (fun m ↦ e.signOld_eq σ _ m) (fun m ↦ by rw [e.signNew_eq, e.sign_eq]) _
      (fun a w ↦ (new.winningCondition w a &&
        e.verifyNew σ (e.publicKey (e.keysOld σ (e.seed s)).1) a) = true)
      (fun a w ↦ (old.winningCondition w (e.forgery a) &&
        e.verifyOld σ (e.keysOld σ (e.seed s)).1 (e.forgery a)) = true)
      fun a L hP ↦ by
        rw [Bool.and_eq_true] at hP ⊢
        exact (hwin σ _ a L hP.2 hP.1).symm
  calc Pr{let b ← new.sampleSeed >>= N}[b = true]
      ≤ Pr{let b ← new.sampleSeed >>= fun s ↦ O (e.seed s)}[b = true] :=
        prEvent_bind_mono_of_forall_le _ _ _ _ _ hstep
    _ = Pr{let b ← old.sampleSeed >>= O}[b = true] := by
        rw [← (e.seed_uniform.bind_left _).prEvent_eq, bind_map_left]

/-- Correctness carries over when what the verifier of `new` is given is the encoding of what the
verifier of `old` is given. -/
theorem Encoding.correct (e : Encoding old new) (toSigned : Req → Resp → Option F)
    (toSigned' : Req' → Resp' → Option F')
    (hsigned : ∀ σ pk m r f', toSigned' m (e.response r) = some f' →
      ∃ f, toSigned (e.request m) r = some f ∧
        (e.verifyOld σ pk f = true → e.verifyNew σ (e.publicKey pk) f' = true))
    (h : Correct old toSigned) : Correct new toSigned' := by
  intro s m
  refine le_antisymm (prEvent_le_one _) ?_
  rw [← h (e.seed s) (e.request m)]
  refine prEvent_runWithRandomPermutation_le _ _ _ _ fun σ ↦ ?_
  simp only [roundTrip, simulateQ_bind, e.keysOld_eq, e.keysNew_eq, e.signOld_eq, e.signNew_eq,
    pure_bind, e.sign_eq, e.publicKey_eq]
  rcases hc : toSigned' m (e.response (e.signOld σ (e.keysOld σ (e.seed s)).2 (e.request m)))
    with _ | f'
  · simp
  · obtain ⟨f, hf, himp⟩ := hsigned σ (e.keysOld σ (e.seed s)).1 m _ f' hc
    simp only [hf, e.verifyOld_eq, e.verifyNew_eq]
    rcases hv : e.verifyOld σ (e.keysOld σ (e.seed s)).1 f with _ | _
    · simp
    · simp [himp hv]

end leanSphincs.Model
