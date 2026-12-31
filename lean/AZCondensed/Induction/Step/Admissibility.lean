module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.sigmaLE
public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.structureFunction
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.ladderScale
public import AZCondensed.Frozen.Defs.molecularRatio
import AZCondensed.Prelim.Cubes.Geometry
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-! # Admissibility of the fresh multiplier on the first child cube -/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal BigOperators Pointwise

namespace AZCondensed.Induction

noncomputable section

/-- The two lower scales in the first triple are earlier rungs. -/
theorem induction_previous_scales (g₀ h : ℤ) (J k : ℕ) (hk : J + 1 ≤ k) :
    ladderScale g₀ h k - h = ladderScale g₀ h (k - 1) ∧
    ladderScale g₀ h k - ((J : ℤ) + 1) * h = ladderScale g₀ h (k - 1 - J) := by
  unfold ladderScale
  rw [Int.natCast_sub (by omega : J ≤ k - 1), Int.natCast_sub (by omega : 1 ≤ k)]
  push_cast
  constructor <;> ring

private theorem local_le_sigmaLE {d : ℕ} (M : ABKModel d) (L : ℤ) (Q : Set (Vec d)) :
    ((⨆ k ≤ L, ⨆ x ∈ Q, MeasurableSpace.comap
      (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
      MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}) ≤ sigmaLE M L := by
  unfold sigmaLE
  apply sup_le_sup_right
  refine iSup_le fun k ↦ iSup_le fun hk ↦ iSup_le fun x ↦ iSup_le fun _ ↦ ?_
  exact ((ShellField.measurable_eval x).comp
    (Cutoff.measurable_shellCoordinate_shellIndexSigma (Set.mem_Iic.mpr hk))).comap_le

private theorem fresh_child_geometry {d : ℕ} {m L : ℤ} {z : Vec d}
    (hL : L ≤ m) (hz : z ∈ cube 0 (m - 2)) :
    cube z (L - 2) ⊆ cube (0 : Vec d) m ∧
    ∀ x ∈ cube z (L - 2), ∀ a ∈ frontier (cube (0 : Vec d) m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x - a) := by
  have hscale : (3 : ℝ) ^ (L - 2) ≤ (3 : ℝ) ^ (m - 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have he : (3 : ℝ) ^ (m - 2) = (3 : ℝ) ^ m / 9 := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hbound (x : Vec d) (hx : x ∈ cube z (L - 2)) (i : Fin d) :
      |x i| < (3 : ℝ) ^ m / 9 := by
    have hzi := Prelim.mem_cube_iff_coord.mp hz i
    simp only [Pi.zero_apply, sub_zero, he] at hzi
    have hxi := Prelim.mem_cube_iff_coord.mp hx i
    have htri := abs_add_le (x i - z i) (z i)
    rw [sub_add_cancel] at htri
    rw [he] at hscale
    linarith only [hxi, hzi, hscale, htri]
  have hpos : 0 < (3 : ℝ) ^ m := by positivity
  constructor
  · intro x hx
    rw [Prelim.mem_cube_iff_coord]
    intro i
    simp only [Pi.zero_apply, sub_zero]
    linarith only [hbound x hx i, hpos]
  · intro x hx a ha
    have hnot : a ∉ cube (0 : Vec d) m := by
      intro h
      have hh : a ∈ cube (0 : Vec d) m ∩ frontier (cube (0 : Vec d) m) := ⟨h, ha⟩
      have ho : IsOpen (cube (0 : Vec d) m) := (Model.cube_isDomain 0 m).1
      rw [ho.inter_frontier_eq] at hh
      exact hh
    rw [Prelim.mem_cube_iff_coord] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    simp only [Pi.zero_apply, sub_zero] at hi
    have htri := abs_add_le (a i - x i) (x i)
    rw [sub_add_cancel] at htri
    have hc : |a i - x i| ≤ vecNorm (x - a) := by
      rw [abs_sub_comm]
      exact ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (x - a) i)).trans
        (Algsuperdiff.Section3.Provider.Diffusivity.Corrector.norm_le_vecNorm _)
    linarith only [hi, htri, hc, hbound x hx i, hpos]

/-- Lemma 9.1 (fresh admissibility). The first child cube and its lower-shell observation meet the
fresh multiplier hypotheses. -/
theorem fresh_child_admissibility_of_inputs (d : ℕ) [NeZero d]
    (observations :
    let completedShellRestrictionSigma := fun (M : ABKModel d) (L : ℤ) (Q : Set (Vec d)) ↦
      (⨆ k ≤ L, ⨆ x ∈ Q, MeasurableSpace.comap
        (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
        MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
    let observationNeighborhood := fun (y : Vec d) (n : ℤ) ↦
      {x : Vec d | ∀ i, |x i - y i| ≤ 5 * (3 : ℝ) ^ n / 6}
    ∃ C : ℝ, 0 < C ∧
    (∀ (M : ABKModel d) (γ cstar : ℝ)
    (_hM : IsShellModel M γ cstar) (n m : ℤ) (z y e' : Vec d) (_hm : n + 2 ≤ m)
    (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
    (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
    (_hyz : y ∈ cube z (m - 2)),
    Measurable (observationVector M n e' none z m y) ∧
    @Measurable _ _ (completedShellRestrictionSigma M m (cube z m)) _
      (observationVector M n e' none z m y) ∧
    (Book.Ch02.vecNorm e' = 1 →
      observationNeighborhood y n ⊆ cube z (m - 1) ∧
      ∀ r : ℝ, ∀ hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1),
      let f := fun t : (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} ↦
        observationVector M n e' (some ⟨(r, t.2.1), hr.1, hr.2, t.2.2⟩) z m y t.1
      Measurable f ∧ @Measurable _ _ ((completedShellRestrictionSigma M m (cube z m)).prod inferInstance) _ f)) ∧
    (∀ (M : ABKModel d) (γ cstar : ℝ)
    (_hM : IsShellModel M γ cstar) (_hR : IsRotationInvariant M)
    (n m : ℤ) (z : Fin d → ℤ) (e e' : Vec d) (_hm : n + 2 ≤ m)
    (_he : Book.Ch02.vecNorm e = 1) (_he' : e' ≠ 0) (p : ℝ) (_hp : 1 ≤ p),
    observationMoment M n e' none p m z =
      ENNReal.ofReal (Book.Ch02.vecNorm e' ^ p) * structureFunction M n e e' p m) ∧
    (∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
    (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
    (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
    y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
    υ ∈ cube 0 0 → ∀ u : H1Function (cube z m), ContinuousOn u.toFun (cube z m) →
    let K := observationNeighborhood y n
    let yυ := y + (3 : ℝ) ^ n • υ
    max |vecDot e' (volumeAverageVec (cube y n) u.grad)| (|u (yυ + r • e') - u yυ| / r) ≤
      C * (3 : ℝ) ^ (-n) * (sSup (u.toFun '' K) - sInf (u.toFun '' K))) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ (n m : ℤ) (z y e' : Vec d), n + 2 ≤ m →
    (∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ)) →
    (∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ)) →
    y ∈ cube z (m - 2) → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : ℝ) (υ : Vec d), (3 : ℝ) ^ (n - 2) < r → r ≤ (3 : ℝ) ^ (n - 1) →
    υ ∈ cube 0 0 → ∀ (u : Ω → H1Function (cube z m)),
    (∀ ω, ContinuousOn (u ω).toFun (cube z m)) →
    Measurable (fun t : Ω × {x : Vec d // x ∈ cube z m} ↦ u t.1 t.2.1) →
    ∀ q : ℝ, 1 ≤ q →
    let K := observationNeighborhood y n
    let yυ := y + (3 : ℝ) ^ n • υ
    max (eLpNorm (fun ω ↦ vecDot e' (volumeAverageVec (cube y n) (u ω).grad)) (ENNReal.ofReal q) μ)
      (eLpNorm (fun ω ↦ u ω (yυ + r • e') - u ω yυ) (ENNReal.ofReal q) μ / ENNReal.ofReal r) ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (-n)) *
        ⨆ x ∈ K, eLpNorm (fun ω ↦ u ω x) (ENNReal.ofReal q) μ))
    {J : ℕ} (hJ : 64 ≤ J) {γ cstar C₀ lam p : ℝ} (hcstar : 0 < cstar)
    (hC₀ : max 256 (3 * (J : ℝ)) ≤ C₀)
    (hγ : 0 < γ) (hγmax : γ ≤ C₀⁻¹) (hr : p ^ 2 * γ * blockLength γ ≤ C₀⁻¹)
    (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (n g₀ : ℤ) (hg₀ : n + 2 ≤ g₀)
    (hρ : molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ)
    (e' : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n)
    (k : ℕ) (hk : 3 * J ≤ k) :
    let h := blockLength γ
    let m := ladderScale g₀ h k
    let L := m - h
    let L' := m - ((J : ℤ) + 1) * h
    L = ladderScale g₀ h (k - 1) ∧ L' = ladderScale g₀ h (k - 1 - J) ∧
    1 ≤ h ∧ h ≤ 3 * (J : ℤ) * h ∧ p ^ 2 * γ * h ≤ 1 ∧
    molecularRatio M.nu γ cstar L ≤ molecularRatio M.nu γ cstar (n + 2) ∧
    molecularRatio M.nu γ cstar (n + 2) ≤ lam / h ∧
    ∀ zi ∈ cellIndex d (L - 2) (m - 2),
    let z : Vec d := (3 : ℝ) ^ (L - 2) • fun i ↦ (zi i : ℝ)
    let U := cube z (L - 2)
    NullMeasurableSet U volume ∧ U ⊆ cube 0 m ∧ 0 < volume U ∧
    (∀ x ∈ U, ∀ a ∈ U, vecNorm (x - a) ≤ Real.sqrt d * (3 : ℝ) ^ L) ∧
    (∀ x ∈ U, ∀ a ∈ frontier (cube 0 m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x - a)) ∧
    ∀ y : Vec d, (∃ yi : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (yi i : ℝ)) →
      y ∈ cube z (L - 2) → Measurable[sigmaLE M L] (observationVector M n e' obs z L y) := by
  intro h m L L'
  have h256 := (le_max_left (256 : ℝ) _).trans hC₀
  have hinv : C₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hlog : Real.logb 3 γ < 0 := Real.logb_neg (by norm_num) hγ (hγmax.trans_lt hinv)
  have hh : 1 ≤ h := by
    have : 0 < blockLength γ := Int.ceil_pos.mpr (mul_pos (by norm_num) (abs_pos.mpr hlog.ne))
    omega
  have hJh : h ≤ 3 * (J : ℤ) * h := by
    have hJ' : (1 : ℤ) ≤ 3 * (J : ℤ) := by omega
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ' (show 0 ≤ h by omega)
  obtain ⟨hL, hL'⟩ := induction_previous_scales g₀ h J k (by omega)
  have hLn : n + 2 ≤ L := by
    rw [show L = ladderScale g₀ h (k - 1) from hL, ladderScale]
    exact hg₀.trans (le_add_of_nonneg_right (by positivity : 0 ≤ (↑(k - 1) : ℤ) * h))
  have hmolec : molecularRatio M.nu γ cstar L ≤ molecularRatio M.nu γ cstar (n + 2) := by
    unfold molecularRatio
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hLn) (by positivity))) hcstar.le
  refine ⟨hL, hL', hh, hJh, hr.trans hinv.le, hmolec, hρ, ?_⟩
  intro zi hzi z U
  have hz : z ∈ cube 0 (m - 2) := by simpa only [cube, zero_vadd, cellIndex, Set.mem_ofPred_eq] using hzi
  have hLm : L ≤ m := sub_le_self _ (by omega)
  obtain ⟨hsub, hdist⟩ := fresh_child_geometry hLm hz
  have hvol : 0 < volume U := by
    apply pos_of_ne_zero
    intro hzero
    have hpos : 0 < ((3 : ℝ) ^ (L - 2)) ^ d := by positivity
    have hv := Prelim.volume_cube_toReal z (L - 2)
    change (volume U).toReal = _ at hv
    rw [hzero, ENNReal.toReal_zero] at hv
    exact hpos.ne' hv.symm
  refine ⟨(Model.cube_isDomain z (L - 2)).1.measurableSet.nullMeasurableSet, hsub, hvol, ?_, hdist, ?_⟩
  · intro x hx a ha
    have hnorm : ‖x - a‖ ≤ (3 : ℝ) ^ (L - 2) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs]
      have htri := abs_sub (x i - z i) (a i - z i)
      rw [sub_sub_sub_cancel_right] at htri
      linarith only [htri, Prelim.mem_cube_iff_coord.mp hx i, Prelim.mem_cube_iff_coord.mp ha i]
    exact (Algsuperdiff.Section3.Provider.Diffusivity.Corrector.vecNorm_le_sqrt_dim_mul_norm _).trans
      (mul_le_mul_of_nonneg_left (hnorm.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))
        (Real.sqrt_nonneg _))
  · intro y hy hyz
    obtain ⟨_, _, hobs, _, _, _⟩ := observations
    have h := hobs M γ cstar hM n L z y e' hLn ⟨zi, rfl⟩ hy hyz
    have hle := local_le_sigmaLE M L (cube z L)
    cases obs with
    | none => exact h.2.1.mono hle le_rfl
    | some rv =>
      rcases rv with ⟨⟨r, v⟩, hr₁, hr₂, hv⟩
      let g : (ℤ → ShellField d) → (ℤ → ShellField d) × {v : Vec d // v ∈ cube 0 0} :=
        fun ω ↦ (ω, ⟨v, hv⟩)
      have hm := ((h.2.2 he').2 r ⟨hr₁, hr₂⟩).2
      let σ : MeasurableSpace (ℤ → ShellField d) :=
        (⨆ k ≤ L, ⨆ x ∈ cube z L, MeasurableSpace.comap
          (fun ω : ℤ → ShellField d ↦ ω k x) inferInstance) ⊔
          MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0}
      have hg : @Measurable _ _ σ (σ.prod inferInstance) g :=
        (@measurable_id _ σ).prodMk measurable_const
      exact (hm.comp hg).mono hle le_rfl

end

end AZCondensed.Induction
