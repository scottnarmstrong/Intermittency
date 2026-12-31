module

public import AZCondensed.Model.Induction.pairObservationRemainder
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.threeScaleLadder
public import Algsuperdiff.Section4.Support.Events
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AZCondensed.Slopes.Tilt2.ObservationTransport
import AZCondensed.Slopes.Tilt2.FreshSupport
import AZCondensed.Slopes.Tilt2.Ladder
import AZCondensed.TwoLevel.StartupB.Measurable
import AZCondensed.Slopes.Tilt.TerminalMoment
import AZCondensed.Local.Response.FreshResponse
import AZCondensed.TwoLevel.StartupA.Pointwise
import AZCondensed.TwoLevel.StartupA.Summation
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Ambient.BlockMatrix
import Algsuperdiff.Section3.Cutoff.Symmetry
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The pair ending at the observation scale. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal Matrix.Norms.L2Operator

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem tilt_base_index (n : ℤ) : (0 : Fin d → ℤ) ∈ cellIndex d n n := by
  change triadicLatticePoint n (0 : Fin d → ℤ) ∈ openCubeSet (originCube d n)
  have he : triadicLatticePoint n (0 : Fin d → ℤ) = 0 := by
    ext i
    simp [triadicLatticePoint]
  rw [he, mem_openCubeSet_originCube_iff]
  intro i
  simp only [Pi.zero_apply]
  have hpos : 0 < (1 / 2 : ℝ) * (3 : ℝ) ^ n := by positivity
  exact ⟨by linarith only [hpos], hpos⟩

private theorem tilt_fresh_zero_average (M : ABKModel d) (n : ℤ) (ω : ℤ → ShellField d) :
    volumeAverageMat (cube (0 : Vec d) n) (freshTensor M 0 (n + 2) 0 ω) = 0 := by
  have hsub := (Startup.startup_fresh_average_geometry (show n + 2 ≤ n + 2 by rfl)
    (a := (0 : Fin d → ℤ)) (by simpa only [add_sub_cancel_right] using tilt_base_index n)).2.1
  have he : triadicLatticePoint n (0 : Fin d → ℤ) = 0 := by ext i; simp [triadicLatticePoint]
  rw [he] at hsub
  ext i j
  unfold volumeAverageMat volumeAverage
  have hzero := Local.Response.freshSolutionZeroTrace_zero_gap M 0 (n + 2) ω (Pi.single j 1)
  have hg : (fun y ↦ freshTensor M 0 (n + 2) 0 ω y i j) =ᵐ[volume.restrict (cube (0 : Vec d) n)] 0 := by
    have hg₀ := Lp.coeFn_zero (μ := volume.restrict (cube (0 : Vec d) (n + 2))) (Vec d) 2
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hg₀] with y hy
    simp only [freshTensor, hzero, map_zero]
    exact congrFun hy i
  rw [integral_eq_zero_of_ae hg, mul_zero]
  rfl

private theorem tilt_terminal_product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun ω ↦ f ω * g ω) (ENNReal.ofReal q) μ ≤
      eLpNorm f (ENNReal.ofReal (2 * q)) μ * eLpNorm g (ENNReal.ofReal (2 * q)) μ := by
  have : ENNReal.HolderTriple (ENNReal.ofReal (2 * q)) (ENNReal.ofReal (2 * q))
      (ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos hq,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring⟩
  simpa only [ENNReal.coe_one, one_mul] using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
    (p := ENNReal.ofReal (2 * q)) (q := ENNReal.ofReal (2 * q)) (r := ENNReal.ofReal q)
    (· * ·) 1 (by fun_prop) hf hg
    (Filter.Eventually.of_forall fun ω ↦ by rw [norm_mul, NNReal.coe_one, one_mul])

private theorem tilt_terminal_transpose_bound (A : Mat d) (v : Vec d) :
    vecNorm (matVecMul (matTranspose A) v) ≤ matrixOperatorNorm A * vecNorm v := by
  have h := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose A) v
  rwa [show matrixOperatorNorm (matTranspose A) = matrixOperatorNorm A by
    rw [matrixOperatorNorm_eq_l2_opNorm, matrixOperatorNorm_eq_l2_opNorm,
      show matTranspose A = Matrix.conjTranspose A by ext i j; rfl,
      Matrix.l2_opNorm_conjTranspose]] at h

private theorem tilt_terminal_mix_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ρ D G f : Ω → ℝ} (hρ : AEStronglyMeasurable ρ μ)
    (hG : AEStronglyMeasurable G μ) (hf : AEStronglyMeasurable f μ)
    (hρ₀ : ∀ ω, 0 ≤ ρ ω) (hpoint : ∀ ω, ρ ω ≤ D ω + G ω * f ω)
    {q γ K B : ℝ} (hq : 1 ≤ q) (hγ : 0 < γ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hD : eLpNorm D (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (K * Real.sqrt (q * γ)))
    (hGq : eLpNorm G (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal (1 + 6 * B))
    (hfq : eLpNorm f (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal (K * Real.sqrt (2 * q * γ))) :
    eLpNorm ρ (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal ((K + (1 + 6 * B) * (Real.sqrt 2 * K)) * Real.sqrt (q * γ)) := by
  have hq₀ : 0 < q := by linarith
  have hq₁ : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  calc
    _ ≤ eLpNorm (D + (fun ω ↦ G ω * f ω)) (ENNReal.ofReal q) μ := by
      apply eLpNorm_mono_real hρ
      intro ω
      rw [Real.norm_of_nonneg (hρ₀ ω)]
      exact hpoint ω
    _ ≤ eLpNorm D (ENNReal.ofReal q) μ + eLpNorm (fun ω ↦ G ω * f ω) (ENNReal.ofReal q) μ :=
      eLpNorm_add_le hq₁
    _ ≤ ENNReal.ofReal (K * Real.sqrt (q * γ)) +
        ENNReal.ofReal (1 + 6 * B) * ENNReal.ofReal (K * Real.sqrt (2 * q * γ)) :=
      add_le_add hD ((tilt_terminal_product hG hf hq₀).trans (mul_le_mul' hGq hfq))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        show 2 * q * γ = 2 * (q * γ) by ring, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
      congr 1
      ring

section

variable (J : ℕ) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_g_fresh_moments : ∀ (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
    ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℤ) (g : ℕ) (U : Set (Vec d)),
      NullMeasurableSet U volume → U ⊆ cube z m → 0 < volume U →
    (∀ x ∈ U, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
    ∀ q : ℝ, 1 ≤ q →
    let L : ℤ := m - g
    let B := C * Real.sqrt q * (sigmaBar M L)⁻¹ *
      Real.sqrt (∑ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (2 * γ * k))
    AEStronglyMeasurable (fun ω ↦ volumeAverageMat U (freshTensor M z m g ω)) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (volumeAverageMat U (freshTensor M z m g ω)))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
      B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g))
    (startup :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      let m : ℤ := n + 2 + g
      (∀ k ∈ cellIndex d n (m - 2),
        let y : Vec d := (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)
        let D := fun ω ↦ observationVector M n e' obs 0 m y ω -
          matVecMul (matTranspose (1 + volumeAverageMat (cube y n) (freshTensor M 0 m g ω))) e'
        AEMeasurable D M.P.toMeasure ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
          (∫⁻ ω, (ENNReal.ofReal (Book.Ch02.vecNorm (D ω))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
            ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
      (1 / 2 : ℝ≥0∞) ≤ observationMoment M n e' obs p (n + 2) 0 ∧
      observationMoment M n e' obs p (n + 2) 0 < ⊤ ∧
      (molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
        let S := observationMoment M n e' obs p m 0
        0 < S ∧ S < ⊤ ∧
          |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * (g : ℝ)| ≤
            C * p * Real.sqrt γ))

include hcstar e_g_fresh_moments startup in
private theorem terminal_pair_two_defects :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
    0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ U : ℤ, n + 2 ≤ U → U - (n + 2) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ b ∈ cellIndex d n (U - 2),
    let z := triadicLatticePoint n b
    let η := observationVector M n e' obs z (n + 2) z
    let ρ := pairObservationRemainder M n e' obs 0 z U (n + 2) z
    let μ := M.P.toMeasure
    AEStronglyMeasurable (fun ω ↦ vecNorm (η ω - e')) μ ∧
    AEStronglyMeasurable (fun ω ↦ vecNorm (ρ ω)) μ ∧
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      eLpNorm (fun ω ↦ vecNorm (η ω - e')) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) ∧
      eLpNorm (fun ω ↦ vecNorm (ρ ω)) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨A, hA, H⟩ := startup
  obtain ⟨K, δ, hK, hδ, _, H⟩ := H 0 le_rfl
  obtain ⟨_, B, δ', _, hB, hδ', hδ'₄, Hfresh⟩ := e_g_fresh_moments cstar hcstar
  let C₀ := 4 * A
  let C := K + (1 + 6 * B) * (Real.sqrt 2 * K)
  have hA₀ : 0 < A := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hA)
  have hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀ := hA.trans (by dsimp only [C₀]; linarith)
  refine ⟨C₀, C, min δ (min δ' C₀⁻¹), hC₀, by dsimp only [C]; positivity,
    lt_min hδ (lt_min hδ' (by dsimp only [C₀]; positivity)),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n e' he' obs U hn hU b hb z η ρ μ
  have : NeZero d := neZero_of_model M
  have hδγ := hγmax.trans (min_le_left _ _)
  have hδ'γ := hγmax.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ₁ : γ < 1 := hδ'γ.trans_lt (hδ'₄.trans_lt (by norm_num))
  have hh : 0 < blockLength γ := Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγ₁).ne))
  have h2p : (2 * p) ^ 2 * γ * blockLength γ ≤ A⁻¹ := by
    calc
      _ = 4 * (p ^ 2 * γ * blockLength γ) := by ring
      _ ≤ 4 * C₀⁻¹ := mul_le_mul_of_nonneg_left hr (by norm_num)
      _ = A⁻¹ := by dsimp only [C₀]; field_simp
  let g := (U - (n + 2)).toNat
  have hg : (g : ℤ) = U - (n + 2) := Int.toNat_of_nonneg (by omega)
  have hm : n + 2 + (g : ℤ) = U := by omega
  have hgd : (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ := hg ▸ hU
  have hbig := (H γ hγ hδγ (2 * p) (by linarith) h2p M hM hR n e' he' obs g hgd).1
  rw [hm] at hbig
  obtain ⟨hD, hDb⟩ := hbig b hb
  let P := freshPairMatrix M 0 z U (n + 2)
  let D := fun ω ↦ observationVector M n e' obs 0 U z ω - matVecMul (matTranspose (P ω)) e'
  have heP (ω : ℤ → ShellField d) :
      P ω = 1 + volumeAverageMat (cube z n) (freshTensor M 0 U g ω) := by
    dsimp only [P]
    rw [freshPairMatrix, show n + 2 - 2 = n by omega]
  have hzFormula : z = (3 : ℝ) ^ n • fun i ↦ (b i : ℝ) := rfl
  have hD' : AEMeasurable D μ := by
    simpa only [D, heP, hzFormula, μ] using hD
  have hDb' : ∀ q : ℝ, 1 ≤ q → q ≤ 4 * (2 * p) →
      (∫⁻ ω, (ENNReal.ofReal (vecNorm (D ω))) ^ q ∂μ) ^ (1 / q) ≤ ENNReal.ofReal (K * Real.sqrt (q * γ)) := by
    simpa only [D, heP, hzFormula, μ] using hDb
  have hbase := (H γ hγ hδγ (2 * p) (by linarith) h2p M hM hR n e' he' obs 0 (by positivity)).1
  have hidx : (0 : Fin d → ℤ) ∈ cellIndex d n (n + 2 + ((0 : ℕ) : ℤ) - 2) := by
    simpa only [Nat.cast_zero, add_zero, add_sub_cancel_right] using tilt_base_index n
  obtain ⟨hbaseM, hbaseQ⟩ := hbase 0 hidx
  have hzero : (3 : ℝ) ^ n • (fun i : Fin d ↦ ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
    ext i
    simp
  have hone : matVecMul (1 : Mat d) e' = e' := Matrix.one_mulVec e'
  simp only [Nat.cast_zero, add_zero, hzero, tilt_fresh_zero_average,
    matTranspose, Matrix.transpose_one, hone] at hbaseM hbaseQ
  let f := fun ω ↦ vecNorm (η ω - e')
  let f₀ := fun ω ↦ vecNorm (observationVector M n e' obs 0 (n + 2) 0 ω - e')
  let τ := ShellField.translateSequence z
  have hτ : MeasurePreserving τ μ μ :=
    ⟨ShellField.measurable_translateSequence z, Cutoff.sequenceLaw_stationary M z⟩
  have hf : f = f₀ ∘ τ := by
    funext ω
    have hz : (0 : Vec d) ∈ cube (0 : Vec d) (n + 2 - 2) :=
      Prelim.mem_cube_iff_coord.2 fun i ↦ by simp only [sub_self, abs_zero]; positivity
    have he := observationVector_shift M hR n (n + 2) le_rfl z 0 0 e' he' hz obs ω
    simp only [zero_add] at he
    exact congrArg (fun v ↦ vecNorm (v - e')) he
  have hNorm := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).norm.measurable
  have hf₀ : AEStronglyMeasurable f₀ μ := (hNorm.comp_aemeasurable hbaseM).aestronglyMeasurable
  have hfM : AEStronglyMeasurable f μ := hf.symm ▸ hf₀.comp_quasiMeasurePreserving hτ.quasiMeasurePreserving
  have hfQ (q : ℝ) (hq : 1 ≤ q) (hqp : q ≤ 4 * (2 * p)) :
      eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (K * Real.sqrt (q * γ)) := by
    rw [hf, eLpNorm_comp_measurePreserving hf₀ hτ,
      Startup.startup_eLpNorm_eq_moment (by linarith) hf₀ (fun _ ↦ vecNorm_nonneg _)]
    exact hbaseQ q hq hqp
  obtain ⟨hUn, hUs, hUv, hUi⟩ := Startup.startup_fresh_average_geometry hn hb
  have hP (q : ℝ) (hq : 1 ≤ q) :=
    Hfresh γ hγ hδ'γ M hM hR 0 U g (cube z n) hUn hUs hUv hUi q hq
  have hPF : AEStronglyMeasurable P μ := by
    rw [funext heP]
    exact aestronglyMeasurable_const.add (hP 1 le_rfl).1
  let R := fun ω ↦ matrixOperatorNorm (P ω - 1)
  let G := fun ω ↦ matrixOperatorNorm (P ω)
  have hRme : AEStronglyMeasurable R μ :=
    ShellField.continuous_matrixOperatorNorm.comp_aestronglyMeasurable (hPF.sub aestronglyMeasurable_const)
  have hGme : AEStronglyMeasurable G μ :=
    ShellField.continuous_matrixOperatorNorm.comp_aestronglyMeasurable hPF
  have hρe (ω : ℤ → ShellField d) :
      ρ ω = D ω - matVecMul (matTranspose (P ω)) (η ω - e') := by
    change observationVector M n e' obs 0 U z ω - (P ω).transpose.mulVec (η ω) =
      (observationVector M n e' obs 0 U z ω - (P ω).transpose.mulVec e') -
        (P ω).transpose.mulVec (η ω - e')
    rw [Matrix.mulVec_sub]
    abel
  have hη : AEMeasurable η μ := by
    have hm' : AEMeasurable (fun ω ↦ observationVector M n e' obs 0 (n + 2) 0 (τ ω) - e') μ :=
      hbaseM.comp_quasiMeasurePreserving hτ.quasiMeasurePreserving
    have he : η = fun ω ↦ (observationVector M n e' obs 0 (n + 2) 0 (τ ω) - e') + e' := by
      funext ω
      rw [sub_add_cancel]
      have h := observationVector_shift M hR n (n + 2) le_rfl z 0 0 e' he'
        (Prelim.mem_cube_iff_coord.2 fun i ↦ by simp only [sub_self, abs_zero]; positivity) obs ω
      simpa only [zero_add] using h
    rw [he]
    exact hm'.add_const _
  have hρ : AEMeasurable ρ μ := by
    unfold ρ pairObservationRemainder
    have hy : z ∈ cube (0 : Vec d) (U - 2) := by
      exact Set.mem_vadd_set.2 ⟨z, hb, zero_add _⟩
    exact (TwoLevel.measurable_startup_observation_of_inner M n U 0 z e' obs hn hy he').aemeasurable.sub
      (tilt_aemeasurable_transpose_mulVec hPF.aemeasurable hη)
  have hρM : AEStronglyMeasurable (fun ω ↦ vecNorm (ρ ω)) μ := (hNorm.comp_aemeasurable hρ).aestronglyMeasurable
  refine ⟨hfM, hρM, fun q hq hqp ↦ ?_⟩
  have hq₀ : 0 < q := by linarith
  have hq₂ : 1 ≤ ENNReal.ofReal (2 * q) := by
    simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ 2 * q by linarith)
  have hDnorm : AEStronglyMeasurable (fun ω ↦ vecNorm (D ω)) μ :=
    (hNorm.comp_aemeasurable hD').aestronglyMeasurable
  have hDe : eLpNorm (fun ω ↦ vecNorm (D ω)) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (K * Real.sqrt (q * γ)) := by
    rw [Startup.startup_eLpNorm_eq_moment hq₀ hDnorm (fun _ ↦ vecNorm_nonneg _)]
    exact hDb' q hq (by linarith)
  have hgsmall : γ * g ≤ 1 ∧ 2 * q * γ * g ≤ 4 := by
    have hgZ : (g : ℝ) ≤ 3 * (J : ℝ) * (blockLength γ : ℝ) := by exact_mod_cast hgd
    have hJA : 3 * (J : ℝ) ≤ C₀ := (le_max_right _ _).trans hC₀
    have hCpos : 0 < C₀ := by dsimp only [C₀]; positivity
    have hC : 3 * (J : ℝ) * C₀⁻¹ ≤ 1 := by
      simpa [mul_inv_cancel₀ hCpos.ne'] using mul_le_mul_of_nonneg_right hJA (inv_nonneg.2 hCpos.le)
    have h1 : γ * g ≤ p ^ 2 * γ * blockLength γ * (3 * (J : ℝ)) :=
      (mul_le_mul_of_nonneg_left hgZ hγ.le).trans (by
        nlinarith only [mul_nonneg (show 0 ≤ p ^ 2 - 1 by nlinarith)
          (show 0 ≤ γ * blockLength γ * (3 * (J : ℝ)) by positivity)])
    have h2 : 2 * q * γ * g ≤ 4 * (p ^ 2 * γ * blockLength γ) * (3 * (J : ℝ)) := by
      have hq' : 2 * q ≤ 4 * p ^ 2 := by nlinarith
      calc
        _ ≤ 2 * q * γ * (3 * (J : ℝ) * blockLength γ) :=
          mul_le_mul_of_nonneg_left hgZ (by positivity)
        _ ≤ 4 * p ^ 2 * γ * (3 * (J : ℝ) * blockLength γ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq' hγ.le) (by positivity)
        _ = _ := by ring
    exact ⟨h1.trans (by nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ 3 * (J : ℝ) by positivity)]),
      h2.trans (by nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ 3 * (J : ℝ) by positivity)])⟩
  have hRe : eLpNorm R (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal (6 * B) := by
    obtain ⟨_, h1, h2⟩ := hP (2 * q) (by linarith)
    have h := h1.trans (ENNReal.ofReal_le_ofReal h2)
    have he (ω : ℤ → ShellField d) :
        P ω - 1 = volumeAverageMat (cube z n) (freshTensor M 0 U g ω) := by
      simp only [P, freshPairMatrix, show n + 2 - 2 = n by omega, add_sub_cancel_left, g]
    simp only [R, he]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ B * 2 * 3 := by
        gcongr
        · have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          have h := Real.sqrt_le_sqrt hgsmall.2
          rw [h4] at h
          exact h
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (3 : ℝ)) hgsmall.1
      _ = _ := by ring
  have hGe : eLpNorm G (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal (1 + 6 * B) := by
    calc
      _ ≤ eLpNorm ((fun _ ↦ (1 : ℝ)) + R) (ENNReal.ofReal (2 * q)) μ := by
        apply eLpNorm_mono_real hGme
        intro ω
        rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
        simpa only [Pi.add_apply, G, R, matrixOperatorNorm_one] using
          matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (P ω) 1
      _ ≤ eLpNorm (fun _ ↦ (1 : ℝ)) (ENNReal.ofReal (2 * q)) μ +
          eLpNorm R (ENNReal.ofReal (2 * q)) μ :=
        eLpNorm_add_le hq₂
      _ ≤ _ := by
        have hμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure M.P.toMeasure)
        rw [eLpNorm_const _ (ENNReal.ofReal_pos.2 (by positivity)).ne' (IsProbabilityMeasure.ne_zero μ)]
        simp only [measure_univ, ENNReal.one_rpow, mul_one, enorm_one]
        rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ 6 * B),
          ENNReal.ofReal_one]
        exact add_le_add le_rfl hRe
  constructor
  · exact (hfQ q hq (by linarith)).trans (ENNReal.ofReal_le_ofReal (by
      dsimp only [C]; nlinarith [mul_nonneg (by positivity : 0 ≤ (1 + 6 * B) * (Real.sqrt 2 * K))
        (Real.sqrt_nonneg (q * γ))]))
  · apply tilt_terminal_mix_bound hρM hGme hfM (fun _ ↦ vecNorm_nonneg _) _ hq hγ
      (by linarith) hB.le hDe hGe (hfQ _ (by linarith) (by linarith))
    intro ω
    rw [hρe]
    exact (norm_sub_le (WithLp.toLp 2 (D ω) : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 _)).trans
      (add_le_add le_rfl (tilt_terminal_transpose_bound _ _))

include hcstar e_g_fresh_moments startup in
/-- Equation (8.23). The order-q moment of the last pair remainder is of order `√(qγ)`. -/
theorem terminal_pair_remainder_moment_of_inputs :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
    0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ U : ℤ, n + 2 ≤ U → U - (n + 2) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ b ∈ cellIndex d n (U - 2),
    let z := triadicLatticePoint n b
    let ρ := pairObservationRemainder M n e' obs 0 z U (n + 2) z
    let μ := M.P.toMeasure
    AEMeasurable (fun ω ↦ vecNorm (ρ ω)) μ ∧
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      (∫⁻ ω, (ENNReal.ofReal (vecNorm (ρ ω))) ^ q ∂μ) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) := by
  obtain ⟨C₀, C, γ₀, hC₀, hC, hγ₀, hγ₀', H⟩ :=
    terminal_pair_two_defects J cstar hcstar e_g_fresh_moments startup
  refine ⟨C₀, C, γ₀, hC₀, hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n e' he' obs U hn hU b hb z ρ μ
  obtain ⟨_, hρ, Hρ⟩ := H γ hγ hγmax p hp hr M hM hR n e' he' obs U hn hU b hb
  refine ⟨hρ.aemeasurable, fun q hq hqp ↦ ?_⟩
  rw [← Startup.startup_eLpNorm_eq_moment (by linarith : 0 < q) hρ (fun _ ↦ vecNorm_nonneg _)]
  exact (Hρ q hq hqp).2

include hcstar e_g_fresh_moments startup in
/-- Equation (8.24). The normalized terminal-pair perturbation has order-q moment at most `C√q/p`. -/
theorem terminal_pair_perturbation_moments_of_inputs :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
    0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ U : ℤ, n + 2 ≤ U → U - (n + 2) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ b ∈ cellIndex d n (U - 2),
    let z := triadicLatticePoint n b
    let η := observationVector M n e' obs z (n + 2) z
    let ρ := pairObservationRemainder M n e' obs 0 z U (n + 2) z
    let μ := M.P.toMeasure
    let X := fun ω ↦ vecNorm (η ω - e') + vecNorm (ρ ω) / (p * Real.sqrt γ)
    AEMeasurable X μ ∧
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      (∫⁻ ω, (ENNReal.ofReal (X ω)) ^ q ∂μ) ^ (1 / q) ≤ ENNReal.ofReal (C * Real.sqrt q / p) := by
  obtain ⟨C₀, K, γ₀, hC₀, hK, hγ₀, hγ₀', H⟩ :=
    terminal_pair_two_defects J cstar hcstar e_g_fresh_moments startup
  refine ⟨C₀, 2 * K, γ₀, hC₀, by positivity, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n e' he' obs U hn hU b hb z η ρ μ X
  obtain ⟨hη, hρ, hq⟩ := H γ hγ hγmax p hp hr M hM hR n e' he' obs U hn hU b hb
  let s := p * Real.sqrt γ
  have hs : 0 < s := by dsimp only [s]; positivity
  have hγ₄ : γ ≤ 1 / 4 := (hγmax.trans hγ₀').trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((by norm_num : (4 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀)))
  have hh : (1 : ℝ) ≤ blockLength γ := by
    exact_mod_cast (show 1 ≤ blockLength γ from Int.add_one_le_iff.2 (tilt_blockLength_pos hγ hγ₄))
  have hs₁ : s ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    dsimp only [s]
    rw [mul_pow, Real.sq_sqrt hγ.le, one_pow]
    exact (le_mul_of_one_le_right (by positivity) hh).trans (hr.trans
      (inv_le_one_of_one_le₀ ((by norm_num : (1 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀))))
  have he : X = (fun ω ↦ vecNorm (η ω - e')) + s⁻¹ • (fun ω ↦ vecNorm (ρ ω)) := by
    funext ω
    simp only [X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm, s]
  have hX : AEStronglyMeasurable X μ := he.symm ▸ hη.add (hρ.const_smul s⁻¹)
  refine ⟨hX.aemeasurable, fun q hq₁ hqp ↦ ?_⟩
  have hq₀ : 0 < q := by linarith
  have hq' : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq₁
  rw [← Startup.startup_eLpNorm_eq_moment hq₀ hX
    (fun ω ↦ add_nonneg (vecNorm_nonneg _) (div_nonneg (vecNorm_nonneg _) hs.le)), he]
  refine (eLpNorm_add_le hq').trans ?_
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg (inv_nonneg.2 hs.le)]
  obtain ⟨h₁, h₂⟩ := hq q hq₁ hqp
  refine (add_le_add h₁ (mul_le_mul' le_rfl h₂)).trans ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hs.le), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have he₂ : s⁻¹ * (K * Real.sqrt (q * γ)) = K * Real.sqrt q / p := by
    rw [Real.sqrt_mul hq₀.le]
    dsimp only [s]
    field_simp
  have he₁ : K * Real.sqrt (q * γ) = K * Real.sqrt q / p * s := by
    rw [Real.sqrt_mul hq₀.le]
    dsimp only [s]
    field_simp
  rw [he₂, he₁]
  apply ENNReal.ofReal_le_ofReal
  rw [show 2 * K * Real.sqrt q / p = K * Real.sqrt q / p + K * Real.sqrt q / p by ring]
  exact add_le_add (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ K * Real.sqrt q / p by positivity)) le_rfl

include hcstar e_g_fresh_moments startup in
/-- Proposition 8.3 (last pair). The terminal pair's normalized p-moment is controlled by the fine
moment. -/
theorem terminal_pair_power_moment_of_inputs (hJ : 64 ≤ J) :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
    0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let h := blockLength γ
    let m := ladderScale g₀ h k
    let L' := m - ((J : ℤ) + 1) * h
    let S := fun j ↦ observationMoment M n e' obs p j 0
    maximalHistory S n g₀ h (k - 1) →
    ∀ (i : ℕ) (U : ℤ), U < m →
    (threeScaleLadder n g₀ h J k)[i]? = some U →
    (threeScaleLadder n g₀ h J k)[i + 1]? = some (n + 2) →
    ∀ b ∈ cellIndex d n (U - 2),
    let z := triadicLatticePoint n b
    let η := observationVector M n e' obs z (n + 2) z
    let ρ := pairObservationRemainder M n e' obs 0 z U (n + 2) z
    (∫⁻ ω, ENNReal.ofReal ((vecNorm (η ω) + vecNorm (ρ ω) / (p * Real.sqrt γ)) ^ p) ∂M.P.toMeasure) ≤
      ENNReal.ofReal C * S L' := by
  obtain ⟨C₀, K, γ₀, hC₀, hK, hγ₀, hγ₀', H⟩ :=
    terminal_pair_perturbation_moments_of_inputs J cstar hcstar e_g_fresh_moments startup
  obtain ⟨C, hC, HC⟩ := terminal_pair_moment_of_inputs (d := d) K hK.le
  refine ⟨C₀, C, γ₀, hC₀, hC, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax p hp hr M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h m L' S hist i U hUm hU hlast b hb
  have hγ₄ : γ ≤ 1 / 4 := (hγmax.trans hγ₀').trans (by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((by norm_num : (4 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀)))
  obtain ⟨_, hn, hgap⟩ := tilt_lower_pair_range hγ hγ₄ hg₀ hg₁ hJ hk i hUm hU hlast
  obtain ⟨hX, hXq⟩ := H γ hγ hγmax p hp hr M hM hR n e' he' obs U hn hgap b hb
  exact HC M n e' he' obs p γ hp hγ g₀ J k hJ hk hist U ⟨i, hU, hlast⟩ b hb hX hXq

end

end AZCondensed.Slopes
