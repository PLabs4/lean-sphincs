module

public import leanSphincs.Model.Correctness
public import leanSphincs.Proof.Rpm.Bridge
public import leanSphincs.Proof.Scheme.Correctness

@[expose] public section

/-!
# Correctness over the random permutation

The scheme over the permutation (`rpmScheme`) is correct (`Model.Correct`): a signature that
the signer returns verifies, with probability one over the lazily sampled permutation.

The library's correctness (`Completeness.correct`) is for every fixed Keccak-256 function and every
table of SHAKE256 answers. The algorithms over the permutation only make forward calls of `π`, and a
run of the lazily sampled permutation on forward calls is a run with some function `g` in the place
of `π` (`run_lazy_forward`): a repeated call is answered as before. With `g` fixed, Keccak-256 and
SHAKE256 over it are functions, the SHAKE256 calls read prefixes of one long output
(`shakeFwd_prefix`), and the algorithms are those of the fixed functions
(`Security.Natural.SchemeHom`).
-/

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer
open leanSphincs.Keccak leanSphincs.Model

namespace leanSphincs.Rpm

/-! ## Forward calls of the lazily sampled permutation are calls of a function -/

/-- Forward calls of the permutation, and nothing else. -/
abbrev FwdSpec := KeccakState →ₒ KeccakState

/-- A forward call among the model's oracles. -/
def fwdImpl : QueryImpl FwdSpec (OracleComp RandomPermutationOracles) :=
  fun x ↦ queryPermutation x

/-- Forward calls answered by a function. -/
def fnImpl (g : KeccakState → KeccakState) : QueryImpl FwdSpec Id := fun x ↦ g x

/-- A recorded edge stays recorded when an edge is added at a point that was not. -/
theorem forwardLookup_cons_of_none {E : PermutationEdges KeccakState} {x y x' y' : KeccakState}
    (hx : forwardLookup E x = none) (h : forwardLookup E x' = some y') :
    forwardLookup ((x, y) :: E) x' = some y' := by
  rw [forwardLookup]
  split
  · next heq => rw [heq, h] at hx; cases hx
  · exact h

/-- **A run of forward calls against the lazily sampled permutation is a run against a function**:
the edges recorded before are still recorded after, and every function that agrees with the edges
recorded after gives the run's result. -/
theorem run_lazy_forward {α : Type} (Z : OracleComp FwdSpec α) :
    ∀ (E : PermutationEdges KeccakState) (z : α × PermutationEdges KeccakState),
      z ∈ support ((simulateQ lazyRandomPermutationOracles (simulateQ fwdImpl Z)).run E) →
        (∀ x y, forwardLookup E x = some y → forwardLookup z.2 x = some y) ∧
          ∀ g : KeccakState → KeccakState, (∀ x y, forwardLookup z.2 x = some y → g x = y) →
            simulateQ (fnImpl g) Z = z.1 := by
  induction Z using OracleComp.inductionOn with
  | pure a =>
    intro E z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun _ _ h ↦ h, fun _ _ ↦ rfl⟩
  | query_bind x k ih =>
    intro E z hz
    have hstep : (simulateQ lazyRandomPermutationOracles (simulateQ fwdImpl
        (liftM (FwdSpec.query x) >>= k))).run E =
        (lazyRandomPermutation (.forward x)).run E >>= fun p ↦
          (simulateQ lazyRandomPermutationOracles (simulateQ fwdImpl (k p.1))).run p.2 := by
      simp only [simulateQ_bind, simulateQ_spec_query, fwdImpl, queryPermutation, StateT.run_bind]
      rfl
    rw [hstep, mem_support_bind_iff] at hz
    obtain ⟨⟨y, E₁⟩, hy, hz⟩ := hz
    obtain ⟨hmono, hfn⟩ := ih y E₁ z hz
    have hfirst : (∀ x' y', forwardLookup E x' = some y' → forwardLookup E₁ x' = some y') ∧
        forwardLookup E₁ x = some y := by
      simp only [lazyRandomPermutation, StateT.run_mk] at hy
      rcases hE : forwardLookup E x with _ | y₀
      · rw [hE] at hy
        simp only [support_map, Set.mem_image] at hy
        obtain ⟨y', -, hy'⟩ := hy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy'
        exact ⟨fun x' y' h ↦ forwardLookup_cons_of_none hE h, by simp [forwardLookup]⟩
      · rw [hE] at hy
        simp only [support_pure, Set.mem_singleton_iff] at hy
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
        exact ⟨fun _ _ h ↦ h, hE⟩
    refine ⟨fun x' y' h ↦ hmono x' y' (hfirst.1 x' y' h), fun g hg ↦ ?_⟩
    have hgx : g x = y := hg x y (hmono x y hfirst.2)
    rw [simulateQ_bind, simulateQ_spec_query]
    show simulateQ (fnImpl g) (k (g x)) = z.1
    rw [hgx]
    exact hfn g hg

/-- **A computation of forward calls, run against the lazily sampled permutation, gives a value
that some function in the place of `π` gives.** -/
theorem exists_fn_of_mem_support {α : Type} (Z : OracleComp FwdSpec α) {a : α}
    (ha : a ∈ support (runWithRandomPermutation (simulateQ fwdImpl Z))) :
    ∃ g : KeccakState → KeccakState, simulateQ (fnImpl g) Z = a := by
  rw [runWithRandomPermutation, StateT.run'_eq, support_map] at ha
  obtain ⟨z, hz, rfl⟩ := ha
  obtain ⟨-, hfn⟩ := run_lazy_forward Z [] z hz
  exact ⟨fun x ↦ (forwardLookup z.2 x).getD x, hfn _ fun x y h ↦ by simp [h]⟩

/-! ## The two hashes over forward calls -/

variable [Params]

/-- The two hashes over forward calls of the permutation: `twoHashOverPermutation`, the permutation
called through `FwdSpec`. -/
def twoHashFwd : QueryImpl TwoHash (OracleComp FwdSpec)
  | .inl m => keccakReading <$> (Digest256.toBytes <$>
      keccak256With (fun x ↦ (liftM (FwdSpec.query x) : OracleComp FwdSpec KeccakState)) m)
  | .inr (m, read) => (fun bytes : Vector UInt8 read.bytes ↦ shakeReading bytes.toList) <$>
      shake256With (fun x ↦ (liftM (FwdSpec.query x) : OracleComp FwdSpec KeccakState)) m
        read.bytes

/-- The squeezing phase commutes with a simulation. -/
theorem simulateQ_squeezeWith {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m)
    (π : KeccakState → OracleComp spec KeccakState) : ∀ (more : ℕ) (s : KeccakState),
      simulateQ impl (squeezeWith π more s) = squeezeWith (fun x ↦ simulateQ impl (π x)) more s
  | 0, s => rfl
  | more + 1, s => by
    simp only [squeezeWith, simulateQ_bind, simulateQ_pure]
    congr 1
    funext s'
    rw [simulateQ_squeezeWith impl π more s']

/-- The two hashes over `π` are the two hashes over forward calls, the calls made of `π`. -/
theorem twoHashOverPermutation_eq (t : TwoHash.Domain) :
    twoHashOverPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading) t =
      simulateQ fwdImpl (twoHashFwd t) := by
  rcases t with m | ⟨m, read⟩
  · simp only [twoHashOverPermutation, twoHashFwd, keccak256OverPermutation, keccak256With,
      simulateQ_map, simulateQ_bind, simulateQ_pure, Transfer.simulateQ_absorbWith,
      simulateQ_spec_query, fwdImpl]
  · simp only [twoHashOverPermutation, twoHashFwd, shake256OverPermutation, shake256With,
      simulateQ_map, simulateQ_bind, simulateQ_pure, Transfer.simulateQ_absorbWith,
      simulateQ_squeezeWith, simulateQ_spec_query, fwdImpl]

/-- A computation of the two hashes over `π` is one of forward calls. -/
theorem simulateQ_twoHashOverPermutation_eq {α : Type} (Y : OracleComp TwoHash α) :
    simulateQ (twoHashOverPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)) Y =
      simulateQ fwdImpl (simulateQ twoHashFwd Y) := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1
  funext t
  rw [QueryImpl.apply_compose]
  exact twoHashOverPermutation_eq t

/-! ## The two hashes over a function -/

/-- The two hashes over a function `g` in the place of `π`. -/
def twoHashFn (g : KeccakState → KeccakState) : QueryImpl TwoHash Id :=
  fun t ↦ simulateQ (fnImpl g) (twoHashFwd t)

/-- The squeezing phase over a function has `more + 1` blocks. -/
theorem length_squeezeWith_id (g : KeccakState → Id KeccakState) : ∀ (more : ℕ) (s : KeccakState),
    (Id.run (squeezeWith g more s)).length = more + 1
  | 0, s => rfl
  | more + 1, s => by
    show (rateBytes s :: Id.run (squeezeWith g more (Id.run (g s)))).length = more + 1 + 1
    rw [List.length_cons, length_squeezeWith_id g more]

/-- The squeezing phase over a function: fewer blocks are a prefix of more. -/
theorem squeezeWith_id_prefix (g : KeccakState → Id KeccakState) : ∀ (i j : ℕ) (s : KeccakState),
    i ≤ j → Id.run (squeezeWith g i s) <+: Id.run (squeezeWith g j s)
  | 0, 0, s, _ => List.prefix_refl _
  | 0, j + 1, s, _ => by
    show [rateBytes s] <+: rateBytes s :: Id.run (squeezeWith g j (Id.run (g s)))
    exact ⟨_, rfl⟩
  | i + 1, 0, s, h => absurd h (by omega)
  | i + 1, j + 1, s, h => by
    show rateBytes s :: Id.run (squeezeWith g i (Id.run (g s))) <+:
      rateBytes s :: Id.run (squeezeWith g j (Id.run (g s)))
    exact List.prefix_cons_inj _ |>.mpr (squeezeWith_id_prefix g i j _ (by omega))

/-- The bytes of blocks of 136 bytes. -/
theorem length_flatMap_blocks (l : List (Vector UInt8 136)) :
    (l.flatMap Vector.toList).length = 136 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.flatMap_cons, ih]; omega

/-- **SHAKE256 over a function is one output read to a length**: the first `L` bytes of a read to
`n ≥ L` bytes are the read to `L` bytes. -/
theorem shake256With_id_take (g : KeccakState → Id KeccakState) (m : List UInt8) {L n : ℕ}
    (h : L ≤ n) :
    (Id.run (shake256With g m n)).toList.take L = (Id.run (shake256With g m L)).toList := by
  set s := Id.run (absorbWith g shakePadFirst (m.length / rate) (Vector.replicate 25 0) m) with hs
  have hn : Id.run (shake256With g m n) = Vector.ofFn fun j : Fin n ↦
      ((Id.run (squeezeWith g ((n - 1) / rate) s)).flatMap Vector.toList).getD j.val 0 := rfl
  have hL : Id.run (shake256With g m L) = Vector.ofFn fun j : Fin L ↦
      ((Id.run (squeezeWith g ((L - 1) / rate) s)).flatMap Vector.toList).getD j.val 0 := rfl
  obtain ⟨rest, hrest⟩ := squeezeWith_id_prefix g ((L - 1) / rate) ((n - 1) / rate) s
    (Nat.div_le_div_right (by omega))
  rw [hn, hL, Vector.toList_ofFn, Vector.toList_ofFn]
  refine List.ext_getElem (by simp [h]) fun j h1 h2 ↦ ?_
  have hj : j < L := by simpa using h2
  have hlen : j < ((Id.run (squeezeWith g ((L - 1) / rate) s)).flatMap Vector.toList).length := by
    rw [length_flatMap_blocks, length_squeezeWith_id]
    simp only [rate]
    omega
  simp only [List.getElem_take, List.getElem_ofFn]
  rw [← hrest, List.flatMap_append, List.getD_append _ _ _ _ hlen]

/-- The table of SHAKE256 answers over a function: the output read to the longest read. -/
noncomputable def tableFn (g : KeccakState → KeccakState) (m : List UInt8) : ShakeOutput :=
  shakeXofReading.e₂ (Id.run (shake256With (fun x ↦ (g x : Id KeccakState)) m shakeBytes))

/-- A SHAKE256 call over a function is the prefix it reads of the table's answer. -/
theorem twoHashFn_shake (g : KeccakState → KeccakState) (m : List UInt8) (read : ShakeRead) :
    twoHashFn g (.inr (m, read)) = shakePrefix read (tableFn g m) := by
  have h1 : twoHashFn g (.inr (m, read)) = shakeReading
      (Id.run (shake256With (fun x ↦ (g x : Id KeccakState)) m read.bytes)).toList := by
    simp only [twoHashFn, twoHashFwd, shake256With, simulateQ_map, simulateQ_bind, simulateQ_pure,
      Transfer.simulateQ_absorbWith, simulateQ_squeezeWith, simulateQ_spec_query, fnImpl]
    rfl
  rw [h1, tableFn]
  refine (Eq.trans (shakeXofReading.cut_eq read _) ?_).symm
  exact congrArg shakeReading (shake256With_id_take _ _ read.bytes_le)

/-! ## The algorithms over a function -/

section Fixed

variable (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput)

/-- The two hashes as functions: Keccak-256 `f`, and a SHAKE256 call the prefix it reads of the
table's answer. -/
def fixedHashes : QueryImpl TwoHash Id
  | .inl m => f m
  | .inr (m, read) => shakePrefix read (T m)

/-- Keccak-256 as a function. -/
@[reducible] def idHash : HasQuery HashSpec Id := ⟨f⟩

/-- A SHAKE256 call as a function. -/
@[reducible] def idShake : HasQuery ShakeCallSpec Id := ⟨fun c ↦ shakePrefix c.2 (T c.1)⟩

open Security.Natural in
/-- Evaluating the scheme's hash calls with the two functions preserves the two capabilities. -/
def fixedHom : @SchemeHom _ (OracleComp TwoHash) Id _ _ _ _ (idHash f) (idShake T) :=
  letI := idHash f
  letI := idShake T
  { map := fun x ↦ simulateQ (fixedHashes f T) x
    map_pure := fun a ↦ simulateQ_pure _ a
    map_bind := fun x g ↦ simulateQ_bind _ x g
    map_hash := fun input ↦ simulateQ_spec_query (fixedHashes f T) (.inl input)
    map_shake := fun call ↦ simulateQ_spec_query (fixedHashes f T) (.inr call) }

open Security.Natural in
/-- Evaluating the one-oracle world with `f`, its SHAKE256 calls answered by the table, preserves
the two capabilities. -/
def tableEvalHom :
    @SchemeHom _ (OracleComp HashSpec) Id _ _ _ (@shakeTableCall _ ⟨T⟩) (idHash f) (idShake T) :=
  letI := idHash f
  letI := idShake T
  letI : ShakeTable := ⟨T⟩
  { map := fun x ↦ simulateQ f x
    map_pure := fun a ↦ simulateQ_pure _ a
    map_bind := fun x g ↦ simulateQ_bind _ x g
    map_hash := fun input ↦ simulateQ_spec_query f input
    map_shake := fun call ↦ by
      show simulateQ f (shakePrefix call.2 <$> tableQuery call.1) =
        shakePrefix call.2 (T call.1)
      simp [tableQuery]
      rfl }

/-- Key generation with the two functions is key generation of the one-oracle world, evaluated. -/
theorem simulateQ_fixed_keygen (seed : MasterSeed) :
    simulateQ (fixedHashes f T) (Seeded.keygenFromSeed seed :
        OracleComp TwoHash (PublicKey × Seeded.SecretKey)) =
      evalWithAnswerFn f (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _
        (@shakeTableCall _ ⟨T⟩) seed) :=
  (@Security.Natural.SchemeHom.map_keygenFromSeed _ _ _ _ _ _ _ (idHash f) (idShake T)
    (fixedHom f T) seed).trans
    (@Security.Natural.SchemeHom.map_keygenFromSeed _ _ _ _ _ _ (@shakeTableCall _ ⟨T⟩)
      (idHash f) (idShake T) (tableEvalHom f T) seed).symm

/-- The signer with the two functions is the signer of the one-oracle world, evaluated. -/
theorem simulateQ_fixed_sign (sk : Seeded.SecretKey) (message : Message) :
    simulateQ (fixedHashes f T) (Seeded.sign sk message : OracleComp TwoHash (Option Signature)) =
      evalWithAnswerFn f (@Seeded.sign _ (OracleComp HashSpec) _ _ (@shakeTableCall _ ⟨T⟩) sk
        message) :=
  (@Security.Natural.SchemeHom.map_sign _ _ _ _ _ _ _ (idHash f) (idShake T)
    (fixedHom f T) sk message).trans
    (@Security.Natural.SchemeHom.map_sign _ _ _ _ _ _ (@shakeTableCall _ ⟨T⟩)
      (idHash f) (idShake T) (tableEvalHom f T) sk message).symm

/-- The verifier's Keccak-256 computation with the two functions is the computation evaluated. -/
theorem simulateQ_fixed_keccakOnly {β : Type} (X : OracleComp HashSpec β) :
    simulateQ (fixedHashes f T) (simulateQ keccakOnly X) = evalWithAnswerFn f X := by
  rw [← QueryImpl.simulateQ_compose]
  rfl

end Fixed

/-! ## Correctness -/

/-- What the verifier is given for a message and the signer's answer: the message with the
signature, or nothing when the signer returned none. -/
def claim (message : Message) (response : Option Signature) : Option Forgery :=
  response.map fun signature ↦ ⟨message, signature⟩

/-- Key generation, the signer and the verifier, with the two hashes. -/
noncomputable def roundTrip (seed : MasterSeed) (message : Message) : OracleComp TwoHash Bool := do
  let (publicKey, secretKey) ← scheme.keygen seed
  let response ← scheme.sign secretKey message
  match claim message response with
  | some forgery => scheme.verify publicKey forgery
  | none => pure true

/-- **With the two hashes fixed functions, a signature that the signer returns verifies.** -/
theorem roundTrip_fixed (f : QueryImpl HashSpec Id) (T : HashInput → ShakeOutput)
    (seed : MasterSeed) (message : Message) :
    simulateQ (fixedHashes f T) (roundTrip seed message) = true := by
  simp only [roundTrip, scheme, simulateQ_bind, simulateQ_fixed_keygen, simulateQ_fixed_sign]
  let _ : ShakeTable := ⟨T⟩
  set keys := evalWithAnswerFn f (Seeded.keygenFromSeed seed :
    OracleComp HashSpec (PublicKey × Seeded.SecretKey)) with hkeys
  show simulateQ (fixedHashes f T) (match claim message (evalWithAnswerFn f
      (Seeded.sign keys.2 message : OracleComp HashSpec (Option Signature))) with
    | some forgery => simulateQ keccakOnly
        (Concrete.verify keys.1 forgery.message forgery.signature : OracleComp HashSpec Bool)
    | none => pure true) = true
  rcases hsign : evalWithAnswerFn f (Seeded.sign keys.2 message :
      OracleComp HashSpec (Option Signature)) with _ | signature
  · rfl
  · show simulateQ (fixedHashes f T) (simulateQ keccakOnly
      (Concrete.verify keys.1 message signature : OracleComp HashSpec Bool)) = true
    rw [simulateQ_fixed_keccakOnly]
    exact Completeness.correct f seed keys.1 keys.2 message signature rfl hsign

/-- **leanSphincs over the random permutation is correct**: for every seed and every message, with
key generation, the signer and the verifier run against one lazily sampled random permutation, a
signature that the signer returns verifies, with probability one. -/
theorem rpmScheme_correct : Correct rpmScheme claim := by
  intro seed message
  refine prEvent_eq_one_of_forall_mem_support _ _ fun accepted hacc ↦ ?_
  have hgame : Model.roundTrip rpmScheme claim seed message =
      simulateQ fwdImpl (simulateQ twoHashFwd (roundTrip seed message)) := by
    rw [← simulateQ_twoHashOverPermutation_eq]
    simp only [Model.roundTrip, roundTrip, simulateQ_bind]
    refine bind_congr fun keys ↦ bind_congr fun response ↦ ?_
    rcases claim message response with _ | forgery <;> rfl
  rw [hgame] at hacc
  obtain ⟨g, hg⟩ := exists_fn_of_mem_support _ hacc
  rw [← hg, ← QueryImpl.simulateQ_compose]
  have himpl : (fnImpl g ∘ₛ twoHashFwd : QueryImpl TwoHash Id) =
      fixedHashes (fun m ↦ twoHashFn g (.inl m)) (tableFn g) := by
    funext t
    rcases t with m | ⟨m, read⟩
    · rfl
    · exact twoHashFn_shake g m read
  rw [himpl]
  exact roundTrip_fixed _ _ seed message

end leanSphincs.Rpm
