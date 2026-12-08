module

public import Proof.Generic.OverPermutation
public import Proof.Transfer.TwoHashes
public import Proof.Reduction.Natural
@[expose] public section

/-!
# The scheme with its two hashes

`scheme`: key generation and the signer over Keccak-256 and SHAKE256 as two hash oracles (`TwoHash`),
the verifier over Keccak-256 alone. The verifier is natural in the hash oracles, as key generation
and the signer are, so `rpmScheme` is `scheme` with the two hashes computed over `π`
(`rpmScheme_eq_overPermutation`).
-/

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

namespace leanSphincs.Security.Natural.SchemeHom

variable [Params]

open Concrete

variable {m n : Type → Type} [Monad m] [Monad n]
  [HasQuery HashSpec m] [HasQuery ShakeCallSpec m] [HasQuery HashSpec n] [HasQuery ShakeCallSpec n]
  (φ : SchemeHom m n)

theorem map_otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) (values : ChainIndex → Digest) :
    φ.map (otsLeaf parameter lay tree leaf message counter values) =
      otsLeaf parameter lay tree leaf message counter values := by
  simp only [otsLeaf, φ.map_bind, map_encode]
  congr 1
  funext encoding
  cases encoding with
  | none => simp only [φ.map_pure]
  | some encoding =>
      simp only [φ.map_bind, φ.map_pure, map_sequenceFin, recoverChain, map_chainWalk, map_leafHash]

theorem map_treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (path : Nat → Digest) (levels : Nat) (value : Digest) :
    φ.map (treeFold parameter lay tree leaf path levels value) =
      treeFold parameter lay tree leaf path levels value := by
  induction levels with
  | zero => simp only [treeFold, φ.map_pure]
  | succ levels ih => simp only [treeFold, φ.map_bind, ih, map_ite, map_tweakableHash]

theorem map_forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) (levels : Nat) (value : Digest) :
    φ.map (forsFold parameter index κ leaf path levels value) =
      forsFold parameter index κ leaf path levels value := by
  induction levels with
  | zero => simp only [forsFold, φ.map_pure]
  | succ levels ih =>
      simp only [forsFold, φ.map_bind, ih, map_dite, map_ite, map_tweakableHash, φ.map_pure]

theorem map_treeRecover (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (opening : TreeOpening) :
    φ.map (treeRecover parameter index κ leaf opening) =
      treeRecover parameter index κ leaf opening := by
  simp only [treeRecover, φ.map_bind, map_forsLeafHash, map_forsFold]

theorem map_forsRecover (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (opening : FTree → TreeOpening) :
    φ.map (forsRecover parameter index leaves opening) =
      forsRecover parameter index leaves opening := by
  simp only [forsRecover, φ.map_bind, map_sequenceFin, map_treeRecover, map_forsRootsHash]

theorem map_verifyLayers (parameter : PublicParameter) (index : Index) (signature : Signature)
    (remaining : Nat) (message : HashInput) :
    φ.map (verifyLayers parameter index signature remaining message) =
      verifyLayers parameter index signature remaining message := by
  induction remaining generalizing message with
  | zero => simp only [verifyLayers, φ.map_pure]
  | succ remaining ih =>
      simp only [verifyLayers, map_dite, φ.map_bind, φ.map_pure, map_otsLeaf]
      split
      · congr 1
        funext value
        cases value with
        | none => simp only [φ.map_pure]
        | some value => simp only [φ.map_bind, map_treeFold, map_ite, φ.map_pure, ih]
      · rfl

theorem map_verify (publicKey : PublicKey) (message : Message) (signature : Signature) :
    φ.map (verify publicKey message signature) = verify publicKey message signature := by
  simp only [verify, φ.map_bind, map_messageDigest, map_forsRecover, map_verifyLayers]
  congr 1
  funext digest
  congr 1
  funext forsKey
  congr 1
  funext root
  cases root <;> simp only [φ.map_pure]

end leanSphincs.Security.Natural.SchemeHom

namespace leanSphincs.Rpm

variable [Params]

/-- The two hashes: `.inl x` is Keccak-256 of `x`, `.inr (x, read)` is SHAKE256 of `x` read to
`read.bytes` bytes. -/
abbrev TwoHash := TwoHashSpec HashOutput ShakeOutput ShakeRead

/-- They are the hash calls of the scheme's algorithms. -/
example : TwoHash = SchemeHashSpec := rfl

/-- A computation over Keccak-256 alone, as one over the two hashes. -/
def keccakOnly : QueryImpl HashSpec (OracleComp TwoHash) :=
  fun x ↦ liftM (TwoHash.query (.inl x))

/-- leanSphincs with the two hashes: the uniform seed, key generation, the deterministic signer, the
verifier, and the winning condition: at most `signatureLimit` requests, and a forgery that the signer
did not return. -/
noncomputable def scheme : SchemeWithTwoHashes HashOutput ShakeOutput ShakeRead MasterSeed PublicKey
    Seeded.SecretKey Message (Option Signature) SignedMessage where
  sample := sampleMasterSeed
  keygen seed := (Seeded.keygenFromSeed seed : OracleComp SchemeHashSpec _)
  sign sk message := (Seeded.sign sk message : OracleComp SchemeHashSpec _)
  verify pk signed := simulateQ keccakOnly
    (Concrete.verify pk signed.message signed.signature : OracleComp HashSpec Bool)
  win log forgery :=
    decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery)

open Security.Natural

/-- The two hash oracles answered over `π`. -/
noncomputable def permutationHom :
    SchemeHom (OracleComp TwoHash) (OracleComp RandomPermutationOracles) where
  map := fun x ↦
    simulateQ (twoHashOverPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)) x
  map_pure := fun a ↦ simulateQ_pure _ a
  map_bind := fun x f ↦ simulateQ_bind _ x f
  map_hash := fun input ↦ simulateQ_spec_query
    (twoHashOverPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)) (.inl input)
  map_shake := fun call ↦ simulateQ_spec_query
    (twoHashOverPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)) (.inr call)

/-- No SHAKE256 call: the capability of a computation over Keccak-256 alone. -/
@[reducible] def noShake (m : Type → Type) [Pure m] : HasQuery ShakeCallSpec m := ⟨fun _ ↦ pure 0⟩

/-- The Keccak-256 oracle answered over `π`, for the algorithms that make no SHAKE256 call. -/
noncomputable def keccakPermutationHom :
    @SchemeHom _ (OracleComp HashSpec) (OracleComp RandomPermutationOracles) _ _ _ (noShake _) _
      (noShake _) :=
  letI : HasQuery ShakeCallSpec (OracleComp HashSpec) := noShake _
  letI : HasQuery ShakeCallSpec (OracleComp RandomPermutationOracles) := noShake _
  { map := fun x ↦
      simulateQ (twoHashOverPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading))
        (simulateQ keccakOnly x)
    map_pure := fun a ↦ by rw [simulateQ_pure, simulateQ_pure]
    map_bind := fun x f ↦ by rw [simulateQ_bind, simulateQ_bind]
    map_hash := fun input ↦ by
      show simulateQ _ (simulateQ keccakOnly (liftM (HashSpec.query input))) = _
      rw [simulateQ_spec_query]
      exact simulateQ_spec_query
        (twoHashOverPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)) (.inl input)
    map_shake := fun _ ↦ by
      show simulateQ _ (simulateQ keccakOnly (pure 0)) = pure 0
      rw [simulateQ_pure, simulateQ_pure] }

/-- `rpmScheme` is `scheme` with its two hashes computed over `π`. -/
theorem rpmScheme_eq_overPermutation :
    rpmScheme = scheme.overPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading) := by
  unfold rpmScheme SchemeWithTwoHashes.overPermutation scheme
  congr 1
  · funext seed
    exact (permutationHom.map_keygenFromSeed seed).symm
  · funext secretKey message
    exact (permutationHom.map_sign secretKey message).symm
  · funext publicKey forgery
    exact (@SchemeHom.map_verify _ _ _ _ _ _ (noShake _) _ (noShake _) keccakPermutationHom
      publicKey forgery.message forgery.signature).symm

end leanSphincs.Rpm
