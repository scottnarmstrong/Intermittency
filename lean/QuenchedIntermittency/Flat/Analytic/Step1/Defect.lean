module

public import QuenchedIntermittency.Flat.Analytic.Step1.Laplace
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_E
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatS1_ball

/-! # The defect `Ẽ_ν` (`07-flat.tex`, (e.flat.E))

`Ẽ_ν = sup_{g ∈ 𝒟₁} σ_ν ‖u_g - v_g‖_{L^∞(D)}`, `σ_ν = s_hom,0(ν)`, over a set `𝒟₁` of data of
seminorm at most one (the paper takes a countable dense subset of that set). The sup is over the
essential supremum, in `ℝ≥0∞`. Homogeneity in `g` extends a bound on the unit ball to all `g`. -/

public noncomputable section

open MeasureTheory Homogenization AnomalousScaling IntermittentField DivergenceFormProcess.Form
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

theorem qiflatS1_sol_zero (a : CoeffField d) (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a) :
    qiflatS1_sol a ha 0 =ᵐ[volume.restrict (cube (0 : Vec d) 0)] 0 := by
  filter_upwards [qiflatS1_sol_add_smul a ha 1 0 0] with x hx
  simp only [one_smul, add_zero, one_mul] at hx
  simp only [Pi.zero_apply]
  linarith

omit [NeZero d] in
theorem qiflatS1_semi_smul (t : ℝ) (g : Fin d → qiLittleHolder d) :
    qiflatS1_semi (t • g) = |t| * qiflatS1_semi g := by
  unfold qiflatS1_semi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : (qiholder_val (t • (g i).1)).snd = t • (qiholder_val (g i).1).snd := rfl
  change ‖(qiholder_val (t • (g i).1)).snd‖ = _
  rw [h, norm_smul, Real.norm_eq_abs]
  rfl

omit [NeZero d] in
theorem qiflatS1_semi_nonneg (g : Fin d → qiLittleHolder d) : 0 ≤ qiflatS1_semi g :=
  Finset.sum_nonneg fun _ _ ↦ qiholder_seminorm_nonneg _

omit [NeZero d] in
theorem qiflatS1_semi_le (g : Fin d → qiLittleHolder d) : qiflatS1_semi g ≤ d * ‖g‖ := by
  calc qiflatS1_semi g ≤ ∑ _i : Fin d, ‖g‖ := Finset.sum_le_sum fun i _ ↦ qiflatS1_seminorm_le_norm g i
    _ = d * ‖g‖ := by simp

/-- The defect `s ‖u_g - v_g‖_{L^∞(D)}` is at most `λ ([g] + δ)`, for every `δ > 0`, if its supremum
over a set containing the unit ball of the seminorm is at most `λ`. -/
theorem qiflatS1_defect_le {S : Set (Fin d → qiLittleHolder d)} (hS : qiflatS1_ball d ⊆ S)
    {s : ℝ} (hs : 0 < s) {a : CoeffField d} (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a)
    {lam : ℝ} (_hlam : 0 ≤ lam) (hE : qiflatS1_E S s hs a ha ≤ ENNReal.ofReal lam) (g : Fin d → qiLittleHolder d)
    {δ : ℝ} (hδ : 0 < δ) :
    eLpNorm (fun x ↦ qiflatS1_sol a ha g x - qiflatS1_lap s hs g x) ⊤
      (volume.restrict (cube (0 : Vec d) 0)) ≤ ENNReal.ofReal (lam * (qiflatS1_semi g + δ) / s) := by
  set r := qiflatS1_semi g with hr
  have hr0 : 0 ≤ r := qiflatS1_semi_nonneg g
  have hrδ : 0 < r + δ := by linarith
  set t := (r + δ)⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hrδ
  have hmem : t • g ∈ qiflatS1_ball d := by
    change qiflatS1_semi (t • g) ≤ 1
    rw [qiflatS1_semi_smul, abs_of_pos ht0, ht, ← hr]
    rw [inv_mul_le_iff₀ hrδ]
    linarith
  have h1 := (le_iSup₂ (f := fun g (_ : g ∈ S) ↦ ENNReal.ofReal s * eLpNorm
    (fun x ↦ qiflatS1_sol a ha g x - qiflatS1_lap s hs g x) ⊤
    (volume.restrict (cube (0 : Vec d) 0))) (t • g) (hS hmem)).trans hE
  have he : (fun x ↦ qiflatS1_sol a ha (t • g) x - qiflatS1_lap s hs (t • g) x) =ᵐ[volume.restrict
      (cube (0 : Vec d) 0)] t • fun x ↦ qiflatS1_sol a ha g x - qiflatS1_lap s hs g x := by
    have h2 := qiflatS1_sol_add_smul a ha t g 0
    have h3 := qiflatS1_sol_add_smul _ (const_isUniformlyElliptic hs (cube (0 : Vec d) 0)) t g 0
    rw [add_zero] at h2 h3
    filter_upwards [h2, h3, qiflatS1_sol_zero a ha,
      qiflatS1_sol_zero _ (const_isUniformlyElliptic hs (cube (0 : Vec d) 0))] with x h2 h3 h4 h5
    simp only [qiflatS1_lap, h2, h3, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h4 h5 ⊢
    rw [h4, h5]
    ring
  rw [eLpNorm_congr_ae he, eLpNorm_const_smul, Real.enorm_eq_ofReal ht0.le, ← mul_assoc,
    ← ENNReal.ofReal_mul hs.le] at h1
  have hk : (r + δ) / s * (s * t) = 1 := by
    rw [ht]; field_simp
  calc _ = ENNReal.ofReal ((r + δ) / s) * (ENNReal.ofReal (s * t) * eLpNorm (fun x ↦
        qiflatS1_sol a ha g x - qiflatS1_lap s hs g x) ⊤ (volume.restrict (cube (0 : Vec d) 0))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hk, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal ((r + δ) / s) * ENNReal.ofReal lam := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end QuenchedIntermittency.Flat
