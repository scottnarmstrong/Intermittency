module

public import AZCondensed.Local.ShellB.Correction
public import AZCondensed.Prelim.Fractional.Norms
public import Algsuperdiff.Section4.Support.Dirichlet
import AZCondensed.Local.ShellB.ForcingNorm
import AZCondensed.Prelim.DirichletMap.Boundary
import Algsuperdiff.Section5.Support.SolutionScaling
import AZCondensed.Model.Series.ShellSeries
import AZCondensed.Prelim.Cubes.Geometry

/-! The residual bounds obtained from comparison on the cutoff partition. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section5.Support
open scoped ENNReal NNReal

namespace AZCondensed.Local

section
variable (d J : ℕ)

variable (e_one_partition :
  ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (n : ℤ) (ν σ : ℝ), 0 < ν → 0 < σ →
    ∀ a : CoeffField d,
    (∀ i j : Fin d, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict (cube y n))) →
    (∀ᵐ x ∂volume.restrict (cube y n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
    ∀ (u v : H1Function (cube y n)) (g g' : VectorL2 (cube y n)) (c : ℤ) (_hc : c ≤ n),
      Prelim.fracSeminorm (1 / 4) (cube y n) g < ⊤ →
      IsDivFormWeakSolutionOn a (cube y n) u g →
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube y n) v g' →
      HasZeroTraceDifferenceOn (cube y n) u v →
      let B := ⨆ j : {j // j ∈ cellIndex d c n},
        homogenizationError (y + (3 : ℝ) ^ c • fun k ↦ (j.1 k : ℝ)) c (1 / 16) a (σ)
      (3 : ℝ) ^ (-n) * normalizedL2On (cube y n) (fun x ↦ u x - v x) ≤
        C * homogenizationError y n (1 / 16) a σ *
          Real.sqrt (ν / σ) * vectorNormalizedL2On (cube y n) u.grad +
        C * σ⁻¹ * (B * (1 + B) *
          (Prelim.fracFullNorm c (cube y n) (fun x ↦ g x - volumeAverageVec (cube y n) g)).toReal +
          vectorNormalizedL2On (cube y n) (fun x ↦ g x - g' x)))

variable (l_local_shell_partition_input :
  ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ) (_hLi : L < i) (_him : i ≤ m)
    (hx : x ∈ cube z (m - 2)) (_hsub : cube x i ⊆ cube z m)
    (ω : ℤ → ShellField d) (_hω : Cutoff.LowerTailGood ω) (η ξ : Vec d) (_hξ : euclideanNorm ξ = 1)
    (u w : H1Function (cube x i))
    (_hu : u.toFun =ᵐ[volume.restrict (cube x i)] harmonicCubeFun M z m ω η)
    (_hw : w.toFun =ᵐ[volume.restrict (cube x i)]
      shellComparisonRemainder M z m (m - L).toNat ω η ξ),
    let S := cube x i
    let a : CoeffField d := fun y ↦ coeffField M.nu L ω y
    let B := ⨆ j : {j // j ∈ cellIndex d L i},
        homogenizationError (x + (3 : ℝ) ^ L • fun k ↦ (j.1 k : ℝ)) L (1 / 16) a (sigmaBar M L)
    let K := ShellField.sum (Finset.Ioc L m) ω
    let g := freshComparisonForcing M z x m i L hx ω η
    ∃ (H : H1Function S) (G G' : VectorL2 S),
      let v := u - w + H
      IsWeaklyHarmonicOn S H ∧ HasZeroTraceDifferenceOn S w H ∧
      HasZeroTraceDifferenceOn S u v ∧
      (G : Vec d → Vec d) =ᵐ[volume.restrict S] g ∧
      (G' : Vec d → Vec d) =ᵐ[volume.restrict S] (fun y ↦ matVecMul (K y) ξ) ∧
      Prelim.fracSeminorm (1 / 4) S G < ⊤ ∧
      IsDivFormWeakSolutionOn a S u G ∧
      IsDivFormWeakSolutionOn (fun _ ↦ sigmaBar M L • (1 : Mat d)) S v G' ∧
      B ≤ freshComparisonError M J z x m i L hx ω η ξ)

variable (e_local_fresh_forcing :
  ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ),
    L < i → i ≤ m → ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
    ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
    ∀ (η ξ : Vec d), euclideanNorm ξ = 1 →
    let a : CoeffField d := fun y ↦ coeffField M.nu L ω y
    let B := ENNReal.ofReal (⨆ j : {j // j ∈ cellIndex d L i},
      homogenizationError (x + (3 : ℝ) ^ L • fun k ↦ (j.1 k : ℝ)) L (1 / 16) a (sigmaBar M L))
    let κ := ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
    let Z := ENNReal.ofReal (freshComparisonError M J z x m i L hx ω η ξ)
    let X := ENNReal.ofReal (freshComparisonGradientSize M z x m i L ω η)
    let σ := ENNReal.ofReal (sigmaBar M L)
    let g := freshComparisonForcing M z x m i L hx ω η
    let K := ShellField.sum (Finset.Ioc L m) ω
    let S := cube x i
    σ⁻¹ * (B * (1 + B) * Prelim.fracFullNorm L S g +
      ENNReal.ofReal (vectorNormalizedL2On S (fun y ↦ g y - matVecMul (K y) ξ))) ≤
      (C : ℝ≥0∞) * κ * Z * (1 + Z) ^ (4 : ℕ) * X)

include e_one_partition in
private theorem shellB_partition_residual :
    ∃ C : ℝ≥0, ∀ (M : ABKModel d) (x : Vec d) (i L : ℤ) (_hLi : L ≤ i)
      (ω : ℤ → ShellField d) (u v : H1Function (cube x i))
      (g g' : VectorL2 (cube x i)),
      let S := cube x i
      let a : CoeffField d := fun y ↦ coeffField M.nu L ω y
      let σ := ENNReal.ofReal (sigmaBar M L)
      let E := homogenizationError x i (1 / 16) a (sigmaBar M L)
      let B := ENNReal.ofReal (⨆ j : {j // j ∈ cellIndex d L i},
        homogenizationError (x + (3 : ℝ) ^ L • fun k ↦ (j.1 k : ℝ)) L (1 / 16) a (sigmaBar M L))
      Prelim.fracSeminorm (1 / 4) S g < ⊤ →
      IsDivFormWeakSolutionOn a S u g →
      IsDivFormWeakSolutionOn (fun _ ↦ sigmaBar M L • (1 : Mat d)) S v g' →
      HasZeroTraceDifferenceOn S u v →
      ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On S (fun y ↦ u y - v y)) ≤
        (C : ℝ≥0∞) * (ENNReal.ofReal (E * Real.sqrt (M.nu / sigmaBar M L) *
          vectorNormalizedL2On S u.grad) +
          σ⁻¹ * (B * (1 + B) * Prelim.fracFullNorm L S g +
            ENNReal.ofReal (vectorNormalizedL2On S (fun y ↦ g y - g' y)))) := by
  obtain ⟨C, hC, HC⟩ := e_one_partition
  refine ⟨Real.toNNReal C, ?_⟩
  intro M x i L hLi ω u v g g' S a σ E B hf hu hv htrace
  have hS := Model.cube_isDomain x i
  have hSpos : 0 < volume S := hS.1.measure_pos volume hS.2.2
  have hSfin : volume S ≠ ⊤ := hS.2.1.measure_lt_top.ne
  have hν := M.nu_pos
  have hσ : 0 < sigmaBar M L := (Annealed.sigmaBar M L).2
  have ha := coeffField_isUniformlyElliptic hν L ω hS.2.1
  have hsym : ∀ᵐ y ∂volume.restrict S, a y + matTranspose (a y) = (2 * M.nu) • (1 : Mat d) := by
    refine ae_of_all _ fun y ↦ ?_
    have h := ((Model.shell_series_ae M).2 ω L).2 y
    rw [symmPart_eq_smul_add_transpose] at h
    calc
      _ = (2 : ℝ) • ((1 / 2 : ℝ) • (a y + matTranspose (a y))) := by rw [smul_smul]; norm_num
      _ = _ := by rw [h, smul_smul]
  have H := HC x i M.nu (sigmaBar M L) hν hσ a ha.1 hsym u v g g' L hLi hf hu hv htrace
  let b := ⨆ j : {j // j ∈ cellIndex d L i},
        homogenizationError (x + (3 : ℝ) ^ L • fun k ↦ (j.1 k : ℝ)) L (1 / 16) a (sigmaBar M L)
  have hb : 0 ≤ b := Real.iSup_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hUL2 : 0 ≤ vectorNormalizedL2On S u.grad := normalizedL2On_nonneg _ _
  have hL2 : 0 ≤ vectorNormalizedL2On S (fun y ↦ g y - g' y) := normalizedL2On_nonneg _ _
  have hN := fracFullNorm_center_le L S hSpos hSfin (Lp.memLp g)
  refine (ENNReal.ofReal_le_ofReal H).trans ?_
  have hsplit :
      ENNReal.ofReal (C * E * Real.sqrt (M.nu / sigmaBar M L) * vectorNormalizedL2On S u.grad +
        C * (sigmaBar M L)⁻¹ * (b * (1 + b) *
          (Prelim.fracFullNorm L S (fun y ↦ g y - volumeAverageVec S g)).toReal +
          vectorNormalizedL2On S (fun y ↦ g y - g' y))) =
      ENNReal.ofReal C * (ENNReal.ofReal (E * Real.sqrt (M.nu / sigmaBar M L) *
        vectorNormalizedL2On S u.grad) +
        σ⁻¹ * (B * (1 + B) * ENNReal.ofReal
          (Prelim.fracFullNorm L S (fun y ↦ g y - volumeAverageVec S g)).toReal +
          ENNReal.ofReal (vectorNormalizedL2On S (fun y ↦ g y - g' y)))) := by
    rw [show (C * E * Real.sqrt (M.nu / sigmaBar M L) * vectorNormalizedL2On S u.grad +
        C * (sigmaBar M L)⁻¹ * (b * (1 + b) *
          (Prelim.fracFullNorm L S (fun y ↦ g y - volumeAverageVec S g)).toReal +
          vectorNormalizedL2On S (fun y ↦ g y - g' y))) =
        C * (E * Real.sqrt (M.nu / sigmaBar M L) * vectorNormalizedL2On S u.grad +
          (sigmaBar M L)⁻¹ * (b * (1 + b) *
            (Prelim.fracFullNorm L S (fun y ↦ g y - volumeAverageVec S g)).toReal +
            vectorNormalizedL2On S (fun y ↦ g y - g' y))) by ring]
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le), ENNReal.ofReal_inv_of_pos hσ,
      ENNReal.ofReal_add (by positivity) hL2,
      ENNReal.ofReal_mul (by positivity : 0 ≤ b * (1 + b)), ENNReal.ofReal_mul hb,
      ENNReal.ofReal_add zero_le_one hb, ENNReal.ofReal_one]
  change _ ≤ (Real.toNNReal C : ℝ≥0∞) * _
  rw [ENNReal.ofNNReal_toNNReal]
  refine hsplit.le.trans ?_
  exact mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl
    (add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_toReal_le.trans hN)) le_rfl)))

include e_one_partition l_local_shell_partition_input e_local_fresh_forcing in
/-- Equation (7.23). Comparison with the harmonic replacement bounds the deterministic residual by
the coarse leading error and the combined forcing error. -/
theorem fresh_residual_le_of_inputs :
    ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ) (_hLi : L < i) (_him : i ≤ m)
      (hx : x ∈ cube z (m - 2)) (_hsub : cube x i ⊆ cube z m)
      (ω : ℤ → ShellField d) (_hω : Cutoff.LowerTailGood ω) (η ξ : Vec d) (_hξ : euclideanNorm ξ = 1)
      (u w : H1Function (cube x i))
      (_hu : u.toFun =ᵐ[volume.restrict (cube x i)] harmonicCubeFun M z m ω η)
      (_hw : w.toFun =ᵐ[volume.restrict (cube x i)]
        shellComparisonRemainder M z m (m - L).toNat ω η ξ),
      let S := cube x i
      let κ := ENNReal.ofReal (freshShellDerivativeNorm M z L m ω)
      let Z := ENNReal.ofReal (freshComparisonError M J z x m i L hx ω η ξ)
      let X := ENNReal.ofReal (freshComparisonGradientSize M z x m i L ω η)
      ∃ H : H1Function S, IsWeaklyHarmonicOn S H ∧ HasZeroTraceDifferenceOn S w H ∧
        ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On S (fun y ↦ w y - H y)) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (homogenizationError x i (1 / 16)
            (coeffField M.nu L ω) (sigmaBar M L) * Real.sqrt (M.nu / sigmaBar M L) *
            vectorNormalizedL2On S u.grad) + C * κ * Z * (1 + Z) ^ (4 : ℕ) * X := by
  obtain ⟨C₁, H₁⟩ := shellB_partition_residual d e_one_partition
  obtain ⟨C₂, H₂⟩ := e_local_fresh_forcing
  refine ⟨C₁ + C₁ * C₂, ?_⟩
  intro M z x m i L hLi him hx hsub ω hω η ξ hξ u w hu hw S κ Z X
  obtain ⟨H, G, G', hH, hwH, htr, hg, hg', hf, hsol, hsol', -⟩ :=
    l_local_shell_partition_input M z x m i L hLi him hx hsub ω hω η ξ hξ u w hu hw
  refine ⟨H, hH, hwH, ?_⟩
  have Hres := H₁ M x i L hLi.le ω u (u - w + H) G G' hf hsol hsol' htr
  have hres : (fun y ↦ u y - (u - w + H) y) = (fun y ↦ w y - H y) := by
    funext y
    rw [H1Function.add_toFun, H1Function.sub_toFun]
    ring
  rw [hres] at Hres
  have hnorm : vectorNormalizedL2On S (fun y ↦ G y - G' y) =
      vectorNormalizedL2On S (fun y ↦ freshComparisonForcing M z x m i L hx ω η y -
        matVecMul (ShellField.sum (Finset.Ioc L m) ω y) ξ) := by
    unfold vectorNormalizedL2On normalizedL2On volumeAverage
    have he := hg.sub hg'
    congr 2
    apply integral_congr_ae
    filter_upwards [he] with y hy
    change G y - G' y = _ at hy
    rw [hy]
    rfl
  rw [fracFullNorm_congr_ae L hg, hnorm] at Hres
  have Hf := H₂ M z x m i L hLi him hx hsub ω hω η ξ hξ
  refine Hres.trans ((mul_le_mul' le_rfl (add_le_add le_rfl Hf)).trans ?_)
  rw [mul_add]
  have hC : (C₁ : ℝ≥0∞) ≤ (↑(C₁ + C₁ * C₂) : ℝ≥0∞) := by push_cast; exact le_self_add
  have hC' : (C₁ : ℝ≥0∞) * C₂ ≤ (↑(C₁ + C₁ * C₂) : ℝ≥0∞) := by push_cast; exact le_add_self
  refine add_le_add (mul_le_mul' hC le_rfl) ?_
  calc
    _ = ((C₁ : ℝ≥0∞) * C₂) * κ * Z * (1 + Z) ^ (4 : ℕ) * X := by ring
    _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hC' le_rfl)
      le_rfl) le_rfl) le_rfl

private theorem shellB_vecDot_sub_left (x y z : Vec d) :
    vecDot (x - y) z = vecDot x z - vecDot y z := by
  simp only [sub_eq_add_neg, vecDot_add_left, vecDot_neg_left]

private theorem shellB_sub_equation {S : Set (Vec d)} {a : CoeffField d}
    (ha : IsUniformlyElliptic S a) {u v : H1Function S} {g h : Vec d → Vec d}
    (hg : MemVectorL2 S g) (hh : MemVectorL2 S h)
    (hu : IsDivFormWeakSolutionOn a S u g) (hv : IsDivFormWeakSolutionOn a S v h) :
    IsDivFormWeakSolutionOn a S (u - v) (g - h) := by
  intro ϕ
  have hflux (w : H1Function S) := DirichletMap.memVectorL2_coeff_mul ha w.grad_memVectorL2
  have matSub (A : Mat d) (x y : Vec d) :
      matVecMul A (x - y) = matVecMul A x - matVecMul A y := by
    exact Matrix.mulVec_sub A x y
  simp only [H1Function.sub_grad, matSub, Pi.sub_apply, shellB_vecDot_sub_left]
  rw [integral_sub (integrableOn_vecDot_of_memVectorL2 (hflux u) ϕ.toH1Function.grad_memVectorL2)
    (integrableOn_vecDot_of_memVectorL2 (hflux v) ϕ.toH1Function.grad_memVectorL2),
    integral_sub (integrableOn_vecDot_of_memVectorL2 hg ϕ.toH1Function.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2 hh ϕ.toH1Function.grad_memVectorL2),
    hu ϕ, hv ϕ]
  ring

private theorem shellB_sub_trace {S : Set (Vec d)} {u v h k : H1Function S}
    (hu : HasZeroTraceDifferenceOn S u h) (hv : HasZeroTraceDifferenceOn S v k) :
    HasZeroTraceDifferenceOn S (u - v) (h - k) := by
  obtain ⟨r, hr, hr'⟩ := hu
  obtain ⟨t, ht, ht'⟩ := hv
  refine ⟨r - t, ?_, ?_⟩
  · intro y
    change (u - v).toFun y = (h - k).toFun y + (r.toH1Function - t.toH1Function).toFun y
    simp only [H1Function.sub_toFun, hr y, ht y]
    ring
  · intro y
    change (u - v).grad y = (h - k).grad y + (r.toH1Function - t.toH1Function).grad y
    simp only [H1Function.sub_grad, hr' y, ht' y]
    abel

private theorem shellB_vector_energy_congr {S : Set (Vec d)} {f g : Vec d → Vec d}
    (h : f =ᵐ[volume.restrict S] g) : vectorNormalizedL2On S f = vectorNormalizedL2On S g := by
  unfold vectorNormalizedL2On normalizedL2On volumeAverage
  have he : (∫ y in S, euclideanNorm (f y) ^ 2) = ∫ y in S, euclideanNorm (g y) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [h] with y hy
    rw [hy]
  rw [he]

include e_one_partition l_local_shell_partition_input e_local_fresh_forcing in
/-- Lemma 7.1 (difference defect). Subtract the two comparison equations before applying the
partition estimate. The gradient term is that of the difference, while the two forcing costs add. -/
theorem fresh_difference_residual_le_of_inputs :
    ∃ C : ℝ≥0, ∀ (M : ABKModel d) (x : Vec d) (i L : ℤ) (_hLi : L < i)
      (z : Fin 2 → Vec d) (m : Fin 2 → ℤ)
      (_him : ∀ a, i ≤ m a) (hx : ∀ a, x ∈ cube (z a) (m a - 2))
      (_hsub : ∀ a, cube x i ⊆ cube (z a) (m a))
      (ω : ℤ → ShellField d) (_hω : Cutoff.LowerTailGood ω) (η : Fin 2 → Vec d) (ξ : Vec d)
      (_hξ : euclideanNorm ξ = 1) (u w : Fin 2 → H1Function (cube x i))
      (_hu : ∀ a, (u a).toFun =ᵐ[volume.restrict (cube x i)] harmonicCubeFun M (z a) (m a) ω (η a))
      (_hw : ∀ a, (w a).toFun =ᵐ[volume.restrict (cube x i)]
        shellComparisonRemainder M (z a) (m a) (m a - L).toNat ω (η a) ξ),
      let S := cube x i
      let κ := fun a ↦ ENNReal.ofReal (freshShellDerivativeNorm M (z a) L (m a) ω)
      let Z := fun a ↦ ENNReal.ofReal (freshComparisonError M J (z a) x (m a) i L (hx a) ω (η a) ξ)
      let X := fun a ↦ ENNReal.ofReal (freshComparisonGradientSize M (z a) x (m a) i L ω (η a))
      ∃ H : H1Function S, IsWeaklyHarmonicOn S H ∧ HasZeroTraceDifferenceOn S (w 0 - w 1) H ∧
        ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On S (fun y ↦ (w 0 - w 1) y - H y)) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal (homogenizationError x i (1 / 16)
            (coeffField M.nu L ω) (sigmaBar M L) * Real.sqrt (M.nu / sigmaBar M L) *
            vectorNormalizedL2On S (u 0 - u 1).grad) +
          C * (κ 0 * Z 0 * (1 + Z 0) ^ (4 : ℕ) * X 0 + κ 1 * Z 1 * (1 + Z 1) ^ (4 : ℕ) * X 1) := by
  obtain ⟨C₁, H₁⟩ := shellB_partition_residual d e_one_partition
  obtain ⟨C₂, H₂⟩ := e_local_fresh_forcing
  refine ⟨C₁ + C₁ * C₂, ?_⟩
  intro M x i L hLi z m him hx hsub ω hω η ξ hξ u w hu hw S κ Z X
  have Hp (a : Fin 2) := l_local_shell_partition_input M (z a) x (m a) i L hLi (him a) (hx a)
    (hsub a) ω hω (η a) ξ hξ (u a) (w a) (hu a) (hw a)
  choose H G G' hH hwH htr hg hg' hf hsol hsol' hB using Hp
  let v (a : Fin 2) := u a - w a + H a
  let a : CoeffField d := fun y ↦ coeffField M.nu L ω y
  let σ₀ := sigmaBar M L
  let σ := ENNReal.ofReal σ₀
  let B := ENNReal.ofReal (⨆ j : {j // j ∈ cellIndex d L i},
    homogenizationError (x + (3 : ℝ) ^ L • fun k ↦ (j.1 k : ℝ)) L (1 / 16) a σ₀)
  let ga (j : Fin 2) := freshComparisonForcing M (z j) x (m j) i L (hx j) ω (η j)
  let gb (j : Fin 2) := fun y ↦ matVecMul (ShellField.sum (Finset.Ioc L (m j)) ω y) ξ
  let E (j : Fin 2) := κ j * Z j * (1 + Z j) ^ (4 : ℕ) * X j
  have hS : Bornology.IsBounded S := (Model.cube_isDomain x i).2.1
  have hσ : 0 < σ₀ := (Annealed.sigmaBar M L).2
  have ha : IsUniformlyElliptic S a := coeffField_isUniformlyElliptic M.nu_pos L ω hS
  have hunit : IsUniformlyElliptic S (fun _ ↦ σ₀ • (1 : Mat d)) := by
    refine ⟨fun i j ↦ memLp_top_const _, σ₀, hσ, ae_of_all _ fun _ ξ ↦ ?_⟩
    rw [smul_matVecMul, show matVecMul (1 : Mat d) ξ = ξ from Matrix.one_mulVec ξ, vecDot_smul_right]
    exact le_rfl
  have hDiffG := Lp.coeFn_sub (G 0) (G 1)
  have hDiffG' := Lp.coeFn_sub (G' 0) (G' 1)
  have hEq := (isDivFormWeakSolutionOn_congr_ae hDiffG).2
    (shellB_sub_equation d ha (Lp.memLp (G 0)) (Lp.memLp (G 1)) (hsol 0) (hsol 1))
  have hEq' := (isDivFormWeakSolutionOn_congr_ae hDiffG').2
    (shellB_sub_equation d hunit (Lp.memLp (G' 0)) (Lp.memLp (G' 1)) (hsol' 0) (hsol' 1))
  have hFracLE :
      Prelim.fracFullNorm L S ((G 0 - G 1 : VectorL2 S) : Vec d → Vec d) ≤
        Prelim.fracFullNorm L S (G 0) + Prelim.fracFullNorm L S (G 1) := by
    rw [fracFullNorm_congr_ae L hDiffG]
    have hSdom := Model.cube_isDomain x i
    have hvol : 0 < (volume S).toReal :=
      ENNReal.toReal_pos (hSdom.1.measure_pos volume hSdom.2.2).ne' hSdom.2.1.measure_lt_top.ne
    exact fracFullNorm_sub_le L S hvol (Lp.memLp (G 0)) (Lp.memLp (G 1))
  have hFrac : Prelim.fracSeminorm (1 / 4) S (G 0 - G 1 : VectorL2 S) < ⊤ := by
    have Hf (j : Fin 2) : Prelim.fracFullNorm L S (G j) < ⊤ := by
      unfold Prelim.fracFullNorm
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf j)⟩
    have h := hFracLE.trans_lt (ENNReal.add_lt_top.mpr ⟨Hf 0, Hf 1⟩)
    rw [lt_top_iff_ne_top]
    intro ht
    unfold Prelim.fracFullNorm at h
    rw [ht, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.2 (by positivity))), add_top] at h
    exact lt_irrefl _ h
  have hHsub : IsWeaklyHarmonicOn S (H 0 - H 1) := by
    intro ϕ
    simp only [H1Function.sub_grad, shellB_vecDot_sub_left]
    rw [integral_sub
      (integrableOn_vecDot_of_memVectorL2 (H 0).grad_memVectorL2 ϕ.toH1Function.grad_memVectorL2)
      (integrableOn_vecDot_of_memVectorL2 (H 1).grad_memVectorL2 ϕ.toH1Function.grad_memVectorL2),
      hH 0 ϕ, hH 1 ϕ, sub_self]
  refine ⟨H 0 - H 1, hHsub, shellB_sub_trace d (hwH 0) (hwH 1), ?_⟩
  have Hres := H₁ M x i L hLi.le ω (u 0 - u 1) (v 0 - v 1) (G 0 - G 1) (G' 0 - G' 1) hFrac hEq hEq'
    (shellB_sub_trace d (htr 0) (htr 1))
  have hr : (fun y ↦ (u 0 - u 1) y - (v 0 - v 1) y) = (fun y ↦ (w 0 - w 1) y - (H 0 - H 1) y) := by
    funext y
    dsimp only [v]
    simp only [H1Function.add_toFun, H1Function.sub_toFun]
    ring
  rw [hr] at Hres
  let F (g g' : Vec d → Vec d) := σ⁻¹ * (B * (1 + B) * Prelim.fracFullNorm L S g +
    ENNReal.ofReal (vectorNormalizedL2On S (g - g')))
  have hsum : F (↑(G 0 - G 1) : Vec d → Vec d) (G' 0 - G' 1 : VectorL2 S) ≤
      F (G 0) (G' 0) + F (G 1) (G' 1) := by
    unfold F
    have hL2Diff : vectorNormalizedL2On S
        ((↑(G 0 - G 1) : Vec d → Vec d) - (↑(G' 0 - G' 1) : Vec d → Vec d)) ≤
        vectorNormalizedL2On S ((G 0 : Vec d → Vec d) - G' 0) +
          vectorNormalizedL2On S ((G 1 : Vec d → Vec d) - G' 1) := by
      rw [shellB_vector_energy_congr d (hDiffG.sub hDiffG')]
      rw [show ((G 0 : Vec d → Vec d) - G 1) - ((G' 0 : Vec d → Vec d) - G' 1) =
        ((G 0 : Vec d → Vec d) - G' 0) - ((G 1 : Vec d → Vec d) - G' 1) by abel]
      exact vectorNormalizedL2On_sub_le ((Lp.memLp (G 0)).sub (Lp.memLp (G' 0)))
        ((Lp.memLp (G 1)).sub (Lp.memLp (G' 1)))
    rw [← mul_add, add_add_add_comm, ← mul_add]
    refine mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hFracLE) ?_)
    exact (ENNReal.ofReal_le_ofReal hL2Diff).trans_eq
      (ENNReal.ofReal_add (normalizedL2On_nonneg _ _) (normalizedL2On_nonneg _ _))
  have Hfc (j : Fin 2) : F (G j) (G' j) ≤ (C₂ : ℝ≥0∞) * E j := by
    unfold F
    rw [fracFullNorm_congr_ae L (hg j), shellB_vector_energy_congr d ((hg j).sub (hg' j))]
    change σ⁻¹ * (B * (1 + B) * Prelim.fracFullNorm L S
        (freshComparisonForcing M (z j) x (m j) i L (hx j) ω (η j)) +
      ENNReal.ofReal (vectorNormalizedL2On S (fun y ↦
        freshComparisonForcing M (z j) x (m j) i L (hx j) ω (η j) y -
          matVecMul (ShellField.sum (Finset.Ioc L (m j)) ω y) ξ))) ≤ (C₂ : ℝ≥0∞) * E j
    simpa only [E, mul_assoc] using H₂ M (z j) x (m j) i L hLi (him j) (hx j) (hsub j) ω hω (η j) ξ hξ
  have hforce := hsum.trans (add_le_add (Hfc 0) (Hfc 1))
  rw [← mul_add] at hforce
  refine Hres.trans ((mul_le_mul' le_rfl (add_le_add le_rfl hforce)).trans ?_)
  rw [mul_add, ← mul_assoc]
  have hC : (C₁ : ℝ≥0∞) ≤ (↑(C₁ + C₁ * C₂) : ℝ≥0∞) := by push_cast; exact le_self_add
  have hC' : (C₁ : ℝ≥0∞) * C₂ ≤ (↑(C₁ + C₁ * C₂) : ℝ≥0∞) := by push_cast; exact le_add_self
  exact add_le_add (mul_le_mul' hC le_rfl) (mul_le_mul' hC' le_rfl)

end

end AZCondensed.Local
