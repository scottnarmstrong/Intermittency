module

public import SpontaneousStochasticity.Interfaces.Oplimit
import SpontaneousStochasticity.CurrentOperatorLimit.Event
import SpontaneousStochasticity.CurrentOperatorLimit.ViscousSmoothing
import SpontaneousStochasticity.CurrentOperatorLimit.ZeroExtendL2
import SpontaneousStochasticity.Current.CellFactorGrowth
import SpontaneousStochasticity.Smoothrate.ViscousAdjoint

/-! # The common smoothing bound at positive and zero viscosity -/

public section

namespace SpontaneousStochasticity.CurrentOperatorLimit

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Provider.ExcessDecay
open Cellprob Filter Homogenization MeasureTheory Resolvent Smoothrate
open Interfaces.Closed Interfaces.Oplimit Interfaces.Smoothrate
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal Topology

private theorem oplimit_dyadic_endpoints (i : ℕ) :
    (2 : ℝ) ^ (-(i : ℤ)) = (cellDyadicViscosity i).1 ∧
    (2 : ℝ) ^ (-(i : ℤ) - 1) = (cellDyadicViscosity i).1 / 2 := by
  have h : (2 : ℝ) ^ (-(i : ℤ)) = (cellDyadicViscosity i).1 := by
    rw [zpow_neg, zpow_natCast]
    rfl
  refine ⟨h, ?_⟩
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), h, zpow_one]

private theorem oplimit_dyadic_tendsto :
    Tendsto cellDyadicViscosity atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) := by
  rw [tendsto_comap_iff]
  change Tendsto (fun i : ℕ => ((2 : ℝ) ^ i)⁻¹) atTop (𝓝[>] (0 : ℝ))
  simp_rw [← inv_pow]
  exact tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (by norm_num) (by norm_num)

private theorem oplimit_negate_negate {d : ℕ} {gamma : ℝ} (j : OmegaReg d gamma) :
    killedNegateSample (killedNegateSample j) = j := by
  apply Subtype.ext
  funext n
  apply ShellField.ext
  intro x
  simp only [killedNegateSample, ShellField.negateSequence_apply, ShellField.negate_apply, neg_neg]

private theorem oplimit_negate_sign {d : ℕ} {gamma : ℝ} (j : OmegaReg d gamma) (rev : Bool) :
    killedNegateSample (if rev then killedNegateSample j else j) =
      (if !rev then killedNegateSample j else j) := by
  cases rev
  · rfl
  · exact oplimit_negate_negate j

private theorem oplimit_limit_adjoint {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma) (M : ℕ+)
    (R : Bool → ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ M.val)) →L[ℝ]
      ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ M.val)))
    (hR : ∀ rev, isStrongKilledResolventLimit hg (if rev then killedNegateSample j else j)
      0 ((3 : ℝ) ^ M.val) ⟨1, one_pos⟩ (R rev)) (rev : Bool) :
    ContinuousLinearMap.adjoint (R rev) = R (!rev) := by
  let k := if rev then killedNegateSample j else j
  let r := (3 : ℝ) ^ M.val
  let lam : Set.Ioi (0 : ℝ) := ⟨1, one_pos⟩
  ext g : 1
  apply ext_inner_right ℝ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hpair (n : ℕ) :
      inner ℝ g (toL2 (killedResolvent hg k 0 r (cellDyadicViscosity n).property zero_le_one f)) =
      inner ℝ (toL2 (killedResolvent hg (if !rev then killedNegateSample j else j)
        0 r (cellDyadicViscosity n).property zero_le_one g)) f := by
    let nu := cellDyadicViscosity n
    let T := smoothrateViscousOperator hg k 0 r nu lam
    let S := smoothrateViscousOperator hg (if !rev then killedNegateSample j else j) 0 r nu lam
    have ha : ContinuousLinearMap.adjoint T = S :=
      (adjoint_smoothrateViscousOperator hg k 0 r nu lam).trans
        (congrArg (fun sample => smoothrateViscousOperator hg sample 0 r nu lam)
          (oplimit_negate_sign j rev))
    calc
      _ = inner ℝ g (T f) :=
        congrArg (inner ℝ g) (smoothrateViscousOperator_apply hg k 0 r nu lam f).symm
      _ = inner ℝ (ContinuousLinearMap.adjoint T g) f :=
        (ContinuousLinearMap.adjoint_inner_left T f g).symm
      _ = inner ℝ (S g) f := congrArg (fun D => inner ℝ (D g) f) ha
      _ = _ := congrArg (fun w => inner ℝ w f) (smoothrateViscousOperator_apply hg _ 0 r nu lam g)
  have h₁ := tendsto_const_nhds.inner (𝕜 := ℝ) (x := g) ((hR rev f).comp oplimit_dyadic_tendsto)
  have h₂ := ((hR (!rev) g).comp oplimit_dyadic_tendsto).inner (𝕜 := ℝ) (y := f) tendsto_const_nhds
  exact tendsto_nhds_unique (h₁.congr hpair) h₂

/-- On the common current event the same smoothing constant works for
both signs, for all positive-viscosity blocks, and for the inviscid
limits. The dyadic subsequence is fixed before the load. -/
theorem exists_oplimit_operatorSmoothingAt {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {cells : ℕ+ → Set (ShellSequence d)} {Aop Astar Adiss : Set (ShellSequence d)}
    (hcells : ∀ M, isCurrentsCellEvent hg M (cells M))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaCur gamma cells Aop Astar Adiss) (M : ℕ+)
    (R : Bool → ScalarL2 (triadicCube d M : Set (Vec d)) →L[ℝ]
      ScalarL2 (triadicCube d M : Set (Vec d)))
    (hR : ∀ rev, isStrongKilledResolventLimit hg (if rev then killedNegateSample j else j)
      0 ((3 : ℝ) ^ M.val) ⟨1, one_pos⟩ (R rev)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ rev, operatorSmoothingAt hg
      (if rev then killedNegateSample j else j) M (R rev) A := by
  let Q : Set (Vec d) := triadicCube d M
  let r := (3 : ℝ) ^ M.val
  let K := cellDyadicFactor hg j (originCube d M.val)
  have hjM : j.1 ∈ cells M := Set.mem_iInter.1 hj.1.1.1.2 M
  obtain ⟨G, hG, hgrowth⟩ := Current.current_cellFactor_growth hg M (hcells M) j hjM
  obtain ⟨idx, Kbar, hidx, hKbar, hsub⟩ :=
    currentsBoundedViscositiesStmt_cond d gamma hg cells Aop Astar Adiss hcells j hj M
  obtain ⟨B, hB, hpos⟩ := exists_oplimit_viscous_smoothing (d := d) hg M
  let A := 2 * B * (G + Kbar.toReal)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hp (rev : Bool) (i : ℕ) (nu : Set.Ioi (0 : ℝ))
      (hlo : (cellDyadicViscosity i).1 / 2 ≤ nu.1)
      (hhi : nu.1 ≤ (cellDyadicViscosity i).1) (f : ScalarL2 Q) :
      HasSobolevNormLE (5 / 8) (zeroExtend Q (toL2
        (killedResolvent hg (if rev then killedNegateSample j else j)
          0 r nu.2 zero_le_one f))) (B * (K i).toReal * ‖f‖) :=
    hpos j rev i (hgrowth i).1 nu hlo hhi f
  have hz (rev : Bool) (f : ScalarL2 Q) :
      HasSobolevNormLE (5 / 8) (zeroExtend Q (R rev f)) (B * Kbar.toReal * ‖f‖) := by
    let u (n : ℕ) := toL2 (killedResolvent hg (if rev then killedNegateSample j else j)
      0 r (cellDyadicViscosity (idx n)).2 zero_le_one f)
    have hu : Tendsto u atTop (𝓝 (R rev f)) :=
      (hR rev f).comp (oplimit_dyadic_tendsto.comp hidx.tendsto_atTop)
    refine hasSobolevNormLE_zeroExtend_of_tendsto (triadicCube d M).isOpen.measurableSet
      _ u _ hu _ fun n => ?_
    let nu := cellDyadicViscosity (idx n)
    have hlo : nu.1 / 2 ≤ nu.1 := by linarith only [nu.2]
    obtain ⟨a, b, ha, hb, hn⟩ := hp rev (idx n) nu hlo le_rfl f
    exact ⟨a, b, ha, hb, hn.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hKbar.ne (hsub n)) hB) (norm_nonneg _))⟩
  refine ⟨A, hA, fun rev => ⟨?_, ?_⟩⟩
  · intro i nu hi f
    rw [oplimit_negate_sign]
    have hlo : (cellDyadicViscosity i).1 / 2 ≤ nu.1 := (oplimit_dyadic_endpoints i).2 ▸ hi.1
    have hhi : nu.1 ≤ (cellDyadicViscosity i).1 := (oplimit_dyadic_endpoints i).1 ▸ hi.2
    refine ⟨_, _, hp rev i nu hlo hhi f, hp (!rev) i nu hlo hhi f, ?_⟩
    let N := ‖f‖
    have hN : 0 ≤ N := norm_nonneg _
    change B * (K i).toReal * N + B * (K i).toReal * N ≤ A * (1 + (i : ℝ)) ^ 2 * N
    have hP : 0 ≤ (1 + (i : ℝ)) ^ 2 := sq_nonneg _
    have hK : (K i).toReal ≤ G * (1 + (i : ℝ)) ^ 2 := (hgrowth i).2.2
    calc
      _ = (2 * B * (K i).toReal) * N := by ring
      _ ≤ (2 * B * (G * (1 + (i : ℝ)) ^ 2)) * N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) hN
      _ ≤ (2 * B * ((G + Kbar.toReal) * (1 + (i : ℝ)) ^ 2)) * N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ENNReal.toReal_nonneg) hP)
          (by positivity)) hN
      _ = _ := by dsimp only [A]; ring
  · intro f
    rw [oplimit_limit_adjoint hg j M R hR rev]
    refine ⟨_, _, hz rev f, hz (!rev) f, ?_⟩
    let N := ‖f‖
    change B * Kbar.toReal * N + B * Kbar.toReal * N ≤ A * N
    calc
      _ = (2 * B * Kbar.toReal) * N := by ring
      _ ≤ A * N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left hG) (by positivity)) (norm_nonneg _)

end SpontaneousStochasticity.CurrentOperatorLimit
