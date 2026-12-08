module

public import leanSphincs.Scheme.OverPermutation
public import leanSphincs.Proof.Rom.Game
public import leanSphincs.Proof.Reduction.Natural
public import leanSphincs.Proof.Scheme.Bytes

public import leanSphincs.Proof.Transfer.AdvBudget
@[expose] public section

/-!
# The random-oracle theorems in the form of the transfer

The transfer (`Transfer.rpm_bound`) takes a random-oracle bound on the generic experiment of a
two-hash scheme (`Transfer.romExperiment`): two independent random oracles, Keccak-256's
and SHAKE256's, a SHAKE256 call getting the bytes it reads of the oracle's answer, an adversary that
may query both, and the count of every query of the run, of either oracle. The library's game
(`Game.experiment`, `Model/Game.lean`) is that experiment for `scheme` (`experiment_eq`, an equality
of computations): the same two random oracles from empty caches, the same count, the same game (the
algorithms are natural in their hash calls, `Security.Natural.SchemeHom`). So the library's `bits`
bits of classical security (`SecurityBits`) are the transfer's hypothesis (`romBound_of_bits`).

`shakeXofReading`: how SHAKE256 is read in the two models: over the permutation the bytes of a call
are a little-endian number (`shakeReading`), with the random oracle a call gets the prefix that it
reads of the answer (`shakePrefix`), and the two agree (`cut_eq`: the answer's bytes are the
little-endian number's, `bytesEquivBitVec`).
-/

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

namespace leanSphincs.Rpm

variable [Params]

/-! ## The reading of SHAKE256 -/

/-- **`n` bytes as a little-endian number** of `8 n` bits: byte `i` is bits `8 i … 8 i + 7`. At
`n = 32` the construction is `digestBytesEquivBitVec`'s. -/
def bytesEquivBitVec (n : ℕ) : Vector UInt8 n ≃ BitVec (8 * n) :=
  (arrayVectorEquivFin UInt8 n).trans <|
    (Equiv.arrowCongr (Equiv.refl _) uInt8EquivFin).trans <|
      finFunctionFinEquiv.trans <|
        (finCongr (show 256 ^ n = 2 ^ (8 * n) by rw [pow_mul]; norm_num)).trans
          ⟨BitVec.ofFin, BitVec.toFin, fun _ ↦ rfl, fun _ ↦ rfl⟩

omit [Params] in
/-- The little-endian number of `n` bytes is below `256^n`. -/
theorem foldr_bytes_lt : ∀ l : List UInt8,
    l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 < 256 ^ l.length
  | [] => by simp
  | b :: l => by
    have ih := foldr_bytes_lt l
    have hb := b.toNat_lt
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    omega

omit [Params] in
/-- The little-endian number of the first `L` bytes is the number modulo `256^L`. -/
theorem foldr_bytes_take : ∀ (l : List UInt8) (L : ℕ),
    (l.take L).foldr (fun b acc ↦ b.toNat + 256 * acc) 0 =
      l.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 % 256 ^ L
  | [], L => by simp
  | b :: l, 0 => by simp [Nat.mod_one]
  | b :: l, L + 1 => by
    have hb := b.toNat_lt
    simp only [List.take_succ_cons, List.foldr_cons, foldr_bytes_take l L, pow_succ]
    rw [Nat.mul_comm (256 ^ L) 256, Nat.mod_mul]
    have h1 : (b.toNat + 256 * List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 l) % 256 = b.toNat := by
      omega
    have h2 : (b.toNat + 256 * List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 l) / 256 =
        List.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 l := by
      omega
    rw [h1, h2]

omit [Params] in
/-- **`bytesEquivBitVec` is the bytes' little-endian number.** -/
theorem bytesEquivBitVec_toNat (n : ℕ) (d : Vector UInt8 n) :
    (bytesEquivBitVec n d).toNat = d.toList.foldr (fun b acc ↦ b.toNat + 256 * acc) 0 := by
  have hval : (bytesEquivBitVec n d).toNat =
      ∑ i : Fin n, (d[(i : ℕ)]).toNat * 256 ^ (i : ℕ) := by
    change ((finFunctionFinEquiv
      (fun i : Fin n ↦ uInt8EquivFin (d[(i : ℕ)])) : Fin (256 ^ n)) : ℕ) = _
    rw [finFunctionFinEquiv_apply]
    rfl
  have hsum : ∑ i : Fin n, (d[(i : ℕ)]).toNat * 256 ^ (i : ℕ) =
      ∑ i ∈ Finset.range d.toList.length, (d.toList.getD i 0).toNat * 256 ^ i := by
    rw [Vector.length_toList,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ (d.toList.getD i 0).toNat * 256 ^ i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [List.getD_eq_getElem?_getD]
  rw [hval, hsum, foldr_bytes_eq_sum]

theorem shakeBytes_pos : 0 < shakeBytes := by
  have hn := hashBytes_eq
  have hv := numChains_eq
  have : 36 ≤ max numChains (2 ^ forsHeight) := by rw [hv]; exact le_max_left _ _
  unfold shakeBytes
  rw [hn]
  omega

/-- **How SHAKE256 is read in the two models**: its long answer of `shakeBytes` bytes is a
little-endian number (`e₂`); a call of kind `read` reads `read.bytes` bytes, which over the
permutation are read as a little-endian number (`shakeReading`), and with the random oracle are the
prefix of the answer (`shakePrefix`): the same value. A block of the sponge is 136 bytes, and the
long answer is within `⌊(shakeBytes - 1) / 136⌋ + 1` blocks. -/
noncomputable def shakeXofReading :
    XofReading ShakeOutput ShakeRead 136 ((shakeBytes - 1) / 136 + 1) shakeBytes where
  e₂ := bytesEquivBitVec shakeBytes
  len := ShakeRead.bytes
  cut := shakePrefix
  rd := fun _ ↦ shakeReading
  len_le := ShakeRead.bytes_le
  le_blocks := by omega
  rate_pos := by decide
  long_pos := shakeBytes_pos
  cut_eq := fun read w ↦ by
    apply BitVec.eq_of_toNat_eq
    have hlt := foldr_bytes_lt w.toList
    rw [Vector.length_toList] at hlt
    have hpow : (256 : ℕ) ^ read.bytes = 2 ^ (8 * read.bytes) := by rw [pow_mul]; norm_num
    have hle : (256 : ℕ) ^ read.bytes ≤ 2 ^ shakeOutputBits := by
      rw [hpow]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 read.bytes_le)
    rw [shakePrefix_toNat]
    refine Eq.trans (congrArg (· % 2 ^ (8 * read.bytes))
      (bytesEquivBitVec_toNat shakeBytes w)) ?_
    rw [shakeReading, BitVec.toNat_ofNat, foldr_bytes_take, ← hpow]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hle)).symm

/-! ## The library's game is the generic game -/

/-- The library's counted oracles are the transfer's. -/
theorem countedOracle_eq : Game.countedOracle = countedImpl HashOutput ShakeOutput := by
  unfold Game.countedOracle countedImpl
  congr 1
  funext t
  rcases t with _ | _ <;> rfl

open Security.Natural in
/-- The scheme's hash calls answered by the two random oracles: a morphism that preserves the two
capabilities. -/
noncomputable def romHom : SchemeHom (OracleComp SchemeHashSpec) (OracleComp HashWorld) where
  map := fun x ↦ simulateQ (hashW shakePrefix) x
  map_pure := fun a ↦ simulateQ_pure _ a
  map_bind := fun x f ↦ simulateQ_bind _ x f
  map_hash := fun input ↦ simulateQ_spec_query (hashW shakePrefix) (.inl input)
  map_shake := fun call ↦ simulateQ_spec_query (hashW shakePrefix) (.inr call)

open Security.Natural in
/-- The two random oracles among coins and the two random oracles: a morphism that preserves the
two capabilities. -/
noncomputable def liftHom : SchemeHom (OracleComp HashesSpec) (OracleComp HashWorld) where
  map := fun x ↦ liftM x
  map_pure := fun a ↦ liftM_pure a
  map_bind := fun x f ↦ liftM_bind x f
  map_hash := fun input ↦ rfl
  map_shake := fun call ↦ by
    show (liftM (shakePrefix call.2 <$>
      (liftM (HashesSpec.query (.inr call.1)) : OracleComp HashesSpec ShakeOutput)) :
        OracleComp HashWorld ShakeOutput) = _
    rw [liftM_map]
    rfl

/-- Key generation with the scheme's hash calls answered by the two random oracles is the
library's key generation with the two oracles. -/
theorem simulateQ_hashW_keygen (seed : MasterSeed) :
    simulateQ (hashW shakePrefix) (Seeded.keygenFromSeed seed :
        OracleComp SchemeHashSpec (PublicKey × Seeded.SecretKey)) =
      (liftM (Seeded.keygenFromSeed seed : OracleComp HashesSpec (PublicKey × Seeded.SecretKey)) :
        OracleComp HashWorld _) :=
  (romHom.map_keygenFromSeed seed).trans (liftHom.map_keygenFromSeed seed).symm

/-- The signer with the scheme's hash calls answered by the two random oracles is the library's
signer with the two oracles. -/
theorem simulateQ_hashW_sign (sk : Seeded.SecretKey) (message : Message) :
    simulateQ (hashW shakePrefix) (Seeded.sign sk message :
        OracleComp SchemeHashSpec (Option Signature)) =
      (liftM (Seeded.sign sk message : OracleComp HashesSpec (Option Signature)) :
        OracleComp HashWorld _) :=
  (romHom.map_sign sk message).trans (liftHom.map_sign sk message).symm

/-- The verifier's Keccak-256 computation, as Keccak-256 queries of the two hashes answered by the
two random oracles, is the computation lifted. -/
theorem simulateQ_hashW_keccakOnly {β : Type} (X : OracleComp HashSpec β) :
    simulateQ (hashW shakePrefix) (simulateQ keccakOnly X) =
      (liftM X : OracleComp HashWorld β) := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_bind, liftM_bind]
    simp only [simulateQ_spec_query, keccakOnly, ih]
    rfl

/-- **The library's game is the generic game of `scheme`.** -/
theorem gameCore_eq
    (main : PublicKey → OracleComp (World HashOutput ShakeOutput + SigningSpec) Forgery) :
    Game.gameCore ⟨main⟩ = romGame shakePrefix scheme main := by
  simp only [Game.gameCore, romGame, scheme, Transfer.signingOracle, Game.signingOracle,
    simulateQ_hashW_keygen, simulateQ_hashW_sign, simulateQ_hashW_keccakOnly]

/-- **The library's experiment is the generic experiment of `scheme`.** -/
theorem experiment_eq
    (main : PublicKey → OracleComp (World HashOutput ShakeOutput + SigningSpec) Forgery) :
    Game.experiment ⟨main⟩ = romExperiment shakePrefix scheme main := by
  unfold Game.experiment romExperiment
  rw [countedOracle_eq, gameCore_eq]

/-- **The library's random-oracle theorem in the transfer's form.** If the library's scheme has
`bits` bits of classical security in its own game (`Game.HasClassicalSecurityBits`: two random
oracles, every hash call counted), then in the generic game every adversary whose experiment makes
at most `q ≥ 1` hash calls on every outcome (of either hash, the honest parties' included) wins with
probability at most `q / 2^bits`. -/
theorem romBound_of_bits {bits : ℕ} (h : Game.HasClassicalSecurityBits bits) (q : ℕ)
    (hq : 1 ≤ q)
    (main : PublicKey → OracleComp (World HashOutput ShakeOutput + SigningSpec) Forgery)
    (hsupp : ∀ r ∈ support (romExperiment shakePrefix scheme main), r.2 ≤ q) :
    Pr{let r ← romExperiment shakePrefix scheme main}[r.1 = true] ≤
      q / ((2 ^ bits : ℕ) : ℝ≥0∞) := by
  have hbound : Game.HasHashQueryBound ⟨main⟩ q := by
    intro r hr
    rw [experiment_eq] at hr
    exact hsupp r hr
  have := h q hq ⟨main⟩ hbound
  rw [Game.forgeAdvantage, experiment_eq] at this
  exact this

end leanSphincs.Rpm
