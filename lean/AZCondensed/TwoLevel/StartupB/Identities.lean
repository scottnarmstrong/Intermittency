module

public import AZCondensed.Frozen.Defs.defectObservation
public import AZCondensed.Frozen.Defs.observationVector
import AZCondensed.Model.Solution.InteriorRepresentative
public import AZCondensed.Frozen.Defs.cellIndex
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Prelim.Grid.Partition

/-! # Linearity of the two-scale observation difference -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise

namespace AZCondensed.TwoLevel

variable {d : ℕ}

private theorem representative_eq_of_continuous {U : Set (Vec d)} (hU : IsOpen U)
    {f v : Vec d → ℝ} (hv : ContinuousOn v U) (he : v =ᵐ[volume.restrict U] f)
    {x : Vec d} (hx : x ∈ U) : shrinkingAverageLimit f x = v x := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  have hsub' : euclideanBall x r ⊆ U := fun _ hy ↦ hsub (euclideanBall_subset_metricBall hr hy)
  exact shrinkingAverageLimit_eq_of_local hr (hv.mono hsub') (ae_restrict_of_ae_restrict_of_subset hsub' he)

private theorem harmonic_grad_integrable (M : ABKModel d) (z : Vec d) (m : ℤ)
    (ω : ℤ → ShellField d) (ξ : Vec d) :
    Integrable (harmonicCubeGrad M z m ω ξ) (volume.restrict (cube z m)) := by
  have := neZero_of_model M
  have hU : IsOpen (cube z m) ∧ Bornology.IsBounded (cube z m) :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  have : IsFiniteMeasure (volume.restrict (cube z m)) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  unfold harmonicCubeGrad solutionGrad
  exact ((memLp_const (p := (2 : ℝ≥0∞)) ξ).add (Lp.memLp _)).integrable one_le_two

private theorem observation_sub_three (n : ℤ) (e' : Vec d) (obs : Observation d n) (y : Vec d)
    (U : Set (Vec d)) (hU : IsOpen U) (hV : cube y n ⊆ U)
    (f g h : Vec d → ℝ) (df dg dh : Vec d → Vec d)
    (hf : ContinuousOn (shrinkingAverageLimit f) U) (hg : ContinuousOn (shrinkingAverageLimit g) U)
    (hh : ContinuousOn (shrinkingAverageLimit h) U)
    (hf' : shrinkingAverageLimit f =ᵐ[volume.restrict U] f)
    (hg' : shrinkingAverageLimit g =ᵐ[volume.restrict U] g)
    (hh' : shrinkingAverageLimit h =ᵐ[volume.restrict U] h)
    (hdf : Integrable df (volume.restrict U)) (hdg : Integrable dg (volume.restrict U))
    (hdh : Integrable dh (volume.restrict U))
    (hpoints : ∀ rv, obs = some rv → y + (3 : ℝ) ^ n • rv.val.2 ∈ U ∧
      y + (3 : ℝ) ^ n • rv.val.2 + rv.val.1 • e' ∈ U) :
    observationValue n e' obs y (shrinkingAverageLimit (f - g - h)) (df - dg - dh) =
      observationValue n e' obs y (shrinkingAverageLimit f) df -
      observationValue n e' obs y (shrinkingAverageLimit g) dg -
      observationValue n e' obs y (shrinkingAverageLimit h) dh := by
  cases obs with
  | none =>
    have I (F : Vec d → Vec d) (hF : Integrable F (volume.restrict U)) (i : Fin d) :
        Integrable (fun x ↦ F x i) (volume.restrict (cube y n)) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).integrable_comp hF).mono_measure
        (Measure.restrict_mono hV le_rfl)
    have he : volumeAverageVec (cube y n) (df - dg - dh) =
        volumeAverageVec (cube y n) df - volumeAverageVec (cube y n) dg - volumeAverageVec (cube y n) dh := by
      funext i
      simp only [volumeAverageVec, volumeAverage, Pi.sub_apply]
      have hI₁ := integral_sub ((I df hdf i).sub (I dg hdg i)) (I dh hdh i)
      have hI₂ := integral_sub (I df hdf i) (I dg hdg i)
      simp only [Pi.sub_apply] at hI₁ hI₂
      rw [hI₁, hI₂]
      ring
    simp only [observationValue, he]
    change dotProduct e' (_ - _ - _) = _
    rw [dotProduct_sub, dotProduct_sub]
    rfl
  | some rv =>
    have he (x : Vec d) (hx : x ∈ U) : shrinkingAverageLimit (f - g - h) x =
        shrinkingAverageLimit f x - shrinkingAverageLimit g x - shrinkingAverageLimit h x := by
      exact representative_eq_of_continuous hU ((hf.sub hg).sub hh) ((hf'.sub hg').sub hh') hx
    obtain ⟨h1, h2⟩ := hpoints rv rfl
    simp only [observationValue, he _ h1, he _ h2]
    ring

private theorem nested_cube_subset {k l : ℤ} (hkl : k ≤ l) (x : Vec d)
    (a : Fin d → ℤ) (ha : a ∈ cellIndex d k l) :
    cube (x + triadicLatticePoint k a) k ⊆ cube x l := by
  exact (Prelim.cube_subset_cube_iff hkl _ _).2 (by
    rw [add_sub_cancel_left]; exact Prelim.latticePoint_margin hkl ha)

private theorem cube_mono_scale (x : Vec d) {k l : ℤ} (hkl : k ≤ l) : cube x k ⊆ cube x l := by
  rw [Prelim.cube_subset_cube_iff hkl, sub_self, norm_zero, mul_zero, sub_nonneg]
  exact zpow_le_zpow_right₀ (by norm_num) hkl

/-- Both increment endpoints belong to the cube one scale above the observation cell. -/
theorem startup_observation_points_in_cube (n : ℤ) (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1)
    (y : Vec d) (rv : {rv : ℝ × Vec d // (3 : ℝ) ^ (n - 2) < rv.1 ∧
      rv.1 ≤ (3 : ℝ) ^ (n - 1) ∧ rv.2 ∈ cube 0 0}) :
    y + (3 : ℝ) ^ n • rv.val.2 ∈ cube y (n + 1) ∧
      y + (3 : ℝ) ^ n • rv.val.2 + rv.val.1 • e' ∈ cube y (n + 1) := by
  have hr : 0 < rv.val.1 := (by positivity : 0 < (3 : ℝ) ^ (n - 2)).trans rv.property.1
  have h3 : 0 < (3 : ℝ) ^ n := by positivity
  have hpow : (3 : ℝ) ^ (n - 1) = (3 : ℝ) ^ n / 3 := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
  have hpow' : (3 : ℝ) ^ (n + 1) = (3 : ℝ) ^ n * 3 := by
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0)]
  constructor <;> rw [Prelim.mem_cube_iff_coord] <;> intro i
  all_goals
    have hi := Prelim.mem_cube_iff_coord.1 rv.property.2.2 i
    simp only [Pi.zero_apply, sub_zero, zpow_zero, mul_one] at hi
    have hυ : |(3 : ℝ) ^ n * rv.val.2 i| ≤ (3 : ℝ) ^ n / 2 := by
      rw [abs_mul, abs_of_nonneg h3.le]
      linarith only [mul_le_mul_of_nonneg_left hi.le h3.le]
    have hei : |e' i| ≤ 1 := by
      exact (PiLp.norm_apply_le (WithLp.toLp 2 e' : EuclideanSpace ℝ (Fin d)) i).trans he'.le
    have hinc : |rv.val.1 * e' i| ≤ (3 : ℝ) ^ n / 3 := by
      rw [abs_mul, abs_of_nonneg hr.le]
      exact (mul_le_of_le_one_right hr.le hei).trans (rv.property.2.1.trans_eq hpow)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpow']
    first
    | rw [add_sub_cancel_left]; linarith only [hυ, h3]
    | rw [show y i + (3 : ℝ) ^ n * rv.val.2 i + rv.val.1 * e' i - y i =
          (3 : ℝ) ^ n * rv.val.2 i + rv.val.1 * e' i by ring]
      linarith only [abs_add_le ((3 : ℝ) ^ n * rv.val.2 i) (rv.val.1 * e' i), hυ, hinc, h3]

private theorem transpose_mulVec_coord (A : Mat d) (v : Vec d) (i : Fin d) :
    matVecMul (matTranspose A) v i = vecDot v (matVecMul A (Pi.single i 1)) := by
  simp [matVecMul, matTranspose, vecDot, Pi.single_apply, mul_comm]

/-- Equation (8.6). The observation difference of the upper pair is the observation of the
affine-fit slope at the lower scale plus the observed three-scale defect. -/
theorem observation_pair_decomposition_of_inputs
    (e_inc_vector : ∀ {d : ℕ} (M : ABKModel d)
      (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
      (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
      (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
      (_hyz : y ∈ cube z (m - 2))
      (obs : Observation d n)
      (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
      vecDot (observationVector M n e' obs z m y ω) ξ =
        observationValue n e' obs y
          (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
          (harmonicCubeGrad M z m ω ξ))
    (M : ABKModel d) (n m L c : ℤ) (hn : n + 2 ≤ c) (hc : c ≤ L) (hL : L ≤ m)
    (a b j : Fin d → ℤ) (ha : a ∈ cellIndex d (L - 2) (m - 2))
    (hb : b ∈ cellIndex d (c - 2) (L - 2)) (hj : j ∈ cellIndex d n (c - 2))
    (e' : Vec d) (he' : Book.Ch02.vecNorm e' = 1) (obs : Observation d n) (ω : ℤ → ShellField d) :
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let y := z' + triadicLatticePoint n j
    observationVector M n e' obs 0 m y ω -
      matVecMul (matTranspose (freshPairMatrix M 0 z m L ω)) (observationVector M n e' obs z L y ω) =
      matVecMul (matTranspose (twoLevelSigma M m L c z z' ω)) (observationVector M n e' obs z' c y ω) +
        defectObservation M n e' obs m L c z z' y ω := by
  intro z z' y
  have hz' : z' ∈ Set.range (triadicLatticePoint (d := d) (c - 2)) := by
    rw [← Prelim.range_latticePoint_add_eq (show c - 2 ≤ L - 2 by omega) a]
    exact ⟨b, rfl⟩
  obtain ⟨b', hb'⟩ := hz'
  have hy : y ∈ Set.range (triadicLatticePoint (d := d) n) := by
    rw [← Prelim.range_latticePoint_add_eq (show n ≤ c - 2 by omega) b']
    exact ⟨j, by rw [hb']⟩
  have hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (L - 2) • fun i ↦ (k i : ℝ) := ⟨a, rfl⟩
  have hzc : ∃ k : Fin d → ℤ, z' = (3 : ℝ) ^ (c - 2) • fun i ↦ (k i : ℝ) := ⟨b', hb'.symm⟩
  have hy' : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ) := by
    obtain ⟨j', hj'⟩ := hy; exact ⟨j', hj'.symm⟩
  have hS : cube z (L - 2) ⊆ cube (0 : Vec d) (m - 2) := by
    simpa only [zero_add] using nested_cube_subset (by omega : L - 2 ≤ m - 2) (0 : Vec d) a ha
  have hD : cube z' (c - 2) ⊆ cube z (L - 2) := nested_cube_subset (by omega) z b hb
  have hV : cube y n ⊆ cube z' (c - 2) := nested_cube_subset (by omega) z' j hj
  have hyc : y ∈ cube z' (c - 2) := hV (Prelim.mem_cube_iff_coord.2 fun i ↦ by simp only [sub_self, abs_zero]; positivity)
  have hU : cube z' c ⊆ cube z L := by
    rw [Prelim.cube_subset_cube_iff hc]
    have h := (Prelim.cube_subset_cube_iff (by omega : c - 2 ≤ L - 2) _ _).1 hD
    have hpow : (3 : ℝ) ^ (c - 2) ≤ 3 ^ (L - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [show c = c - 2 + 2 by omega, show L = L - 2 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num at ⊢
    linarith only [h, hpow]
  have hW : cube z L ⊆ cube (0 : Vec d) m := by
    rw [Prelim.cube_subset_cube_iff hL]
    have h := (Prelim.cube_subset_cube_iff (by omega : L - 2 ≤ m - 2) _ _).1 hS
    rw [sub_zero] at h
    have hpow : (3 : ℝ) ^ (L - 2) ≤ 3 ^ (m - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [show L = L - 2 + 2 by omega, show m = m - 2 + 2 by omega, zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0),
      zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num at ⊢
    linarith only [h, hpow]
  have hpoints : cube y (n + 1) ⊆ cube z' c := by
    rw [Prelim.cube_subset_cube_iff (by omega)]
    have hi := (Prelim.cube_subset_cube_iff (by omega : n ≤ c - 2) _ _).1 hV
    have hp : (3 : ℝ) ^ n ≤ 3 ^ (c - 2) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), show c = c - 2 + 2 by omega,
      zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num at ⊢
    linarith only [hi, hp, show 0 < (3 : ℝ) ^ (c - 2) by positivity]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, transpose_mulVec_coord, defectObservation]
  rw [e_inc_vector M n L z y e' _ (by omega) hz hy' (hD hyc) obs (fun _ ↦ he') ω,
    e_inc_vector M n c z' y e' _ hn hzc hy' hyc obs (fun _ ↦ he') ω]
  let ξ : Vec d := Pi.single i 1
  let ζ := matVecMul (freshPairMatrix M 0 z m L ω) ξ
  let ψ := matVecMul (twoLevelSigma M m L c z z' ω) ξ
  let f := harmonicCubeFun M 0 m ω ξ
  let g := harmonicCubeFun M z L ω ζ
  let h := harmonicCubeFun M z' c ω ψ
  let df := harmonicCubeGrad M 0 m ω ξ
  let dg := harmonicCubeGrad M z L ω ζ
  let dh := harmonicCubeGrad M z' c ω ψ
  obtain ⟨hf, hf'⟩ := harmonicCubeFun_continuousRepresentative M 0 m ω ξ
  obtain ⟨hg, hg'⟩ := harmonicCubeFun_continuousRepresentative M z L ω ζ
  obtain ⟨hh, hh'⟩ := harmonicCubeFun_continuousRepresentative M z' c ω ψ
  have hsub := observation_sub_three n e' obs y (cube z' c) (Model.cube_isDomain z' c).1
    (hV.trans (cube_mono_scale z' (by omega))) f g h df dg dh
    (hf.mono (hU.trans hW)) (hg.mono hU) hh
    (ae_restrict_of_ae_restrict_of_subset (hU.trans hW) hf') (ae_restrict_of_ae_restrict_of_subset hU hg') hh'
    ((harmonic_grad_integrable M 0 m ω ξ).mono_measure (Measure.restrict_mono (hU.trans hW) le_rfl))
    ((harmonic_grad_integrable M z L ω ζ).mono_measure (Measure.restrict_mono hU le_rfl))
    (harmonic_grad_integrable M z' c ω ψ) (fun rv _ ↦
      let H := startup_observation_points_in_cube n e' he' y rv
      ⟨hpoints H.1, hpoints H.2⟩)
  simp only [observationVector]
  change observationValue n e' obs y (shrinkingAverageLimit f) df -
      observationValue n e' obs y (shrinkingAverageLimit g) dg =
      observationValue n e' obs y (shrinkingAverageLimit h) dh +
        observationValue n e' obs y (shrinkingAverageLimit (f - g - h)) (df - dg - dh)
  rw [hsub]
  ring

end AZCondensed.TwoLevel
