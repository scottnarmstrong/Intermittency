module

public import LagrangianIntermittency.Decay.Mid.Event
public import LagrangianIntermittency.Decay.Fourier.Plancherel
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Root.ExpA.Far
import IntermittentField.Inviscid.Cell.Cover
import SpontaneousStochasticity.Viscous.Exist.Representative
import LagrangianIntermittency.Decay.Coarse.Absorb
import LagrangianIntermittency.Decay.Coarse.Cells
import LagrangianIntermittency.Decay.Semigroup.Times

/-!
# Intermediate frequencies (Proposition 4.8, Step 4)

`sections/12-decay.tex:40-62`, `e.decay.mid`: on the event `𝒢` of `lldec2b_event`, the frequencies
`R₁/t_* < |μ| ≤ δ/τ_{k₀}` carry at most `C (1/R₁ + e^{-c/γ}) |U|` of
`t_*⁻¹ ∫ ‖ŵ(μ)‖² dμ`, in expectation. The paper takes `k₀ = n - 2L`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity DivergenceFormProcess.Form
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace LagrangianIntermittency.Decay

open LagrangianIntermittency.Process

variable {d : ℕ}

/-- The scale of 12:46: if `τ_{k₀}|μ| ≤ δ < τ_l|μ|` and `τ_{k+1} ≤ 18 τ_k`, there is
`k₀ ≤ k < l` with `δ/18 ≤ τ_k|μ| ≤ δ`. -/
private theorem lldec2b_exists_scale {τ : ℤ → ℝ} {k₀ l : ℤ} (hk : k₀ ≤ l) {a δ : ℝ}
    (ha : 0 ≤ a) (h0 : a * τ k₀ ≤ δ) (hl : δ < a * τ l)
    (hstep : ∀ k, k + 1 ≤ l → τ (k + 1) ≤ 18 * τ k) :
    ∃ k, k₀ ≤ k ∧ k < l ∧ δ / 18 ≤ a * τ k ∧ a * τ k ≤ δ := by
  have hk0l : k₀ < l := lt_of_le_of_ne hk fun h ↦ (h0.trans_lt (h ▸ hl)).false
  set s := (Finset.Ico k₀ l).filter fun k ↦ a * τ k ≤ δ with hs
  have hne : s.Nonempty :=
    ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hk0l⟩, h0⟩⟩
  obtain ⟨hmem, hle⟩ := Finset.mem_filter.1 (s.max'_mem hne)
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hmem
  refine ⟨s.max' hne, h1, h2, ?_, hle⟩
  have hnext : δ < a * τ (s.max' hne + 1) := by
    rcases eq_or_lt_of_le (Int.add_one_le_of_lt h2) with h | h
    · rwa [h]
    · refine lt_of_not_ge fun hc ↦ ?_
      have hm : s.max' hne + 1 ∈ s :=
        Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, h⟩, hc⟩
      have := s.le_max' _ hm
      omega
  have := mul_le_mul_of_nonneg_left (hstep _ (Int.add_one_le_of_lt h2)) ha
  linarith

/-- **`e.decay.mid`** (12:48-62). `δ`, `C`, `c`, the threshold `γ₀` and the margin `J` depend only
on `d`, `c*`, `K₀` and `χ₀`. For `U = □_l` with `n' + J ≤ l ≤ m` and `γ (l - k₀) ≤ K₀`, there is
an event `𝒢` with `P[𝒢ᶜ] ≤ 4 e^{-1/γ}` such that, for all `|g| ≤ 2`, probability densities `ρ`,
`R₁ ≥ 1` and `0 < t_* ≤ R₁ τ_{n'}`,
`E[1_𝒢 t_*⁻¹ ∫_{R₁/t_* < |μ| ≤ δ/τ_{k₀}} ‖ŵ(μ)‖²_U dμ] ≤ C (1/R₁ + e^{-c/γ}) |U|`. -/
theorem lldec2b_mid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (K₀ : ℝ) (hK₀ : 0 ≤ K₀) (χ₀ : ℝ → ℝ) (hs : ContDiff ℝ (⊤ : ℕ∞) χ₀)
    (h0 : tsupport χ₀ ⊆ Set.Icc (1 / 8) (7 / 8)) (h1 : ∀ t, |χ₀ t| ≤ 1) :
    ∃ (δ C c γ₀ : ℝ) (J : ℕ), 0 < δ ∧ 0 < C ∧ 0 < c ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ m l k₀ n' : ℤ, k₀ ≤ n' → n' + J ≤ l → l ≤ m →
      γ * ((l : ℝ) - k₀) ≤ K₀ →
    ∃ G : Set (ℤ → ShellField d), MeasurableSet G ∧ G ⊆ OmegaReg d γ ∧
      M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (4 * Real.exp (-γ⁻¹)) ∧
    ∀ g : (ℤ → ShellField d) → Vec d → ℝ, (∀ ω, Measurable (g ω)) → (∀ ω y, ‖g ω y‖ ≤ 2) →
    ∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ → tsupport ρ ⊆ Set.Ioi 0 →
      (∀ s, 0 ≤ ρ s) → ∫ s, ρ s = 1 →
    ∀ T R₁ : ℝ, 0 < T → 1 ≤ R₁ → T ≤ R₁ * diffusiveTime M n' →
      ∫⁻ ω in G, ENNReal.ofReal (T⁻¹ *
          ∫ μ in {μ : ℝ | R₁ / T < |μ| ∧ |μ| ≤ δ / diffusiveTime M k₀},
            ∫ x in cube (0 : Vec d) l,
              ‖lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 l) ρ (g ω)
                (fun t ↦ χ₀ (t / T)) μ x‖ ^ 2) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * (R₁⁻¹ + Real.exp (-(c / γ))) * volume.real (cube (0 : Vec d) l)) := by
  have : NeZero d := ⟨by omega⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := one_pos.trans_le hd1
  obtain ⟨Θ, γE, hΘ, hγE, hγE32, hevent⟩ := lldec2b_event d hd cstar hcstar K₀ hK₀
  obtain ⟨δ, ε, C₀, hδ, hε, hC₀, hdet⟩ := lldec2_mid_det d Θ hΘ
  obtain ⟨CW, hCW, hW⟩ := lldec2b_weight_tail
  obtain ⟨Ct, γt, hCt, hγt, -, htimes⟩ := lldec1a_times d cstar hcstar.1
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (2 * δ) (show (1 : ℝ) < 3 by norm_num)
  have hCW0 : 0 < CW := one_pos.trans_le hCW
  set c₁ : ℝ := (ε / (Real.exp 1 * CW * (d * Ct))) ^ 2 with hc₁
  have hc₁0 : 0 < c₁ := by
    have := Real.exp_pos 1
    positivity
  set Jχ : ℝ := ∫ s, deriv χ₀ s ^ 2 with hJχ
  have hJχ0 : 0 ≤ Jχ := integral_nonneg fun _ ↦ sq_nonneg _
  have hπ := Real.pi_pos
  set C₁ : ℝ := C₀ * (8 * Real.pi * Jχ + 4 * Real.pi) with hC₁
  set C₂ : ℝ := 8 * Real.pi * C₀ * (K₀ * (2 / c₁)) with hC₂
  have hC₁0 : 0 < C₁ :=
    mul_pos hC₀ (add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hJχ0) (by positivity))
  have hC₂0 : 0 ≤ C₂ := mul_nonneg (by positivity) (mul_nonneg hK₀ (by positivity))
  refine ⟨δ, C₁ + C₂, c₁ / 2, min (min γE γt) c₁, J, hδ, add_pos_of_pos_of_nonneg hC₁0 hC₂0,
    half_pos hc₁0, lt_min (lt_min hγE hγt) hc₁0,
    (min_le_left _ _).trans ((min_le_left _ _).trans hγE32),
    fun γ hγ hγle M hM hRot m l k₀ n' hk0 hn' hlm hK ↦ ?_⟩
  have hγE' : γ ≤ γE := hγle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγt' : γ ≤ γt := hγle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγc : γ ≤ c₁ := hγle.trans (min_le_right _ _)
  have hMγ : M.gamma = γ := hM.1
  have hk0l : k₀ ≤ l := by omega
  obtain ⟨G, hGm, hGreg, hGc, hG⟩ :=
    hevent γ hγ.1 hγE' M hM hRot m l k₀ l hk0l le_rfl hlm hK
  refine ⟨G, hGm, hGreg, hGc, fun g hg hg2 ρ hρ hρc hρs hρ0 hρ1 T R₁ hT hR₁ hTR ↦ ?_⟩
  -- the cells
  set I : ℤ → Finset (Fin d → ℤ) := fun k ↦
    if hk : k ≤ l then (finite_cellIndex_of_le hk).toFinset else ∅ with hIdef
  have hI (k : ℤ) (hk : k ≤ l) : (I k : Set (Fin d → ℤ)) = cellIndex d k l := by
    simp only [hIdef, dite_eq_left hk, Set.Finite.coe_toFinset]
  have hmemI (k : ℤ) (hk : k ≤ l) (y) (hy : y ∈ I k) : y ∈ cellIndex d k l := by
    rw [← hI k hk]
    exact Finset.mem_coe.2 hy
  set V : ℤ → (Fin d → ℤ) → Set (Vec d) := fun k y ↦ cube (latticePt k y) k with hVdef
  have hUV : IsOpenBoundedConvexDomain (cube (0 : Vec d) l) := (compare_cube_domain _ _).1
  have hUfin : volume (cube (0 : Vec d) l) ≠ ⊤ :=
    hUV.isBoundedDomain.isBounded.measure_lt_top.ne
  have hVfin (k : ℤ) (y) : volume (V k y) ≠ ⊤ :=
    (compare_cube_domain _ _).1.isBoundedDomain.isBounded.measure_lt_top.ne
  set Bad : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d) := fun k y ↦
    {ω | ENNReal.ofReal (ε / (d * Ct * Real.sqrt γ)) < lldec2b_weight γ k m (V k y) ω}
    with hBad
  have hBadm (k : ℤ) (y) : MeasurableSet (Bad k y) :=
    measurableSet_lt measurable_const (lldec2b_measurable_weight _ _ _ _)
  set A : ℝ := C₁ * volume.real (cube (0 : Vec d) l) / R₁ with hA
  set Bv : ℤ → (Fin d → ℤ) → ℝ := fun k y ↦ 8 * Real.pi * C₀ * volume.real (V k y) with hBv
  have hR0 : 0 < R₁ := one_pos.trans_le hR₁
  have hA0 : 0 ≤ A := div_nonneg (mul_nonneg hC₁0.le measureReal_nonneg) hR0.le
  have hBv0 (k : ℤ) (y) : 0 ≤ Bv k y := mul_nonneg (by positivity) measureReal_nonneg
  set H : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal A +
    ∑ k ∈ Finset.Ico k₀ l, ∑ y ∈ I k, (Bad k y).indicator (fun _ ↦ ENNReal.ofReal (Bv k y)) ω
    with hH
  have hHm : Measurable H := by
    have h (k : ℤ) : Measurable fun ω ↦
        ∑ y ∈ I k, (Bad k y).indicator (fun _ ↦ ENNReal.ofReal (Bv k y)) ω :=
      Finset.measurable_sum _ fun y _ ↦ measurable_const.indicator (hBadm k y)
    exact (Finset.measurable_sum (Finset.Ico k₀ l) fun k _ ↦ h k).const_add _
  -- the bound on `𝒢`
  have hpoint (ω : ℤ → ShellField d) (hω : ω ∈ G) : ENNReal.ofReal (T⁻¹ *
      ∫ μ in {μ : ℝ | R₁ / T < |μ| ∧ |μ| ≤ δ / diffusiveTime M k₀}, ∫ x in cube (0 : Vec d) l,
        ‖lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 l) ρ (g ω)
          (fun t ↦ χ₀ (t / T)) μ x‖ ^ 2) ≤ H ω := by
    have hreg := hGreg hω
    obtain ⟨hLTG, hcell⟩ := hG ω hω
    set w : ℝ → Vec d → ℂ := lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 l) ρ (g ω)
      (fun t ↦ χ₀ (t / T)) with hw
    set f : ℝ → Vec d → ℂ := lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 l) ρ (g ω)
      (deriv fun t ↦ χ₀ (t / T)) with hf
    have hQ : cube (0 : Vec d) l = openCube 0 ((3 : ℝ) ^ l) := ivcell_cube_eq_openCube _ _
    have h3l : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
    have hVo (k : ℤ) (y) : IsOpen (V k y) := (compare_cube_domain _ _).1.isOpen
    -- Plancherel
    have PF := lldec1b_plancherel_deriv hd hγ ⟨M.nu, M.nu_pos⟩ m ω hUV.isOpen (hg ω) (hg2 ω)
      hρ hρc hρ0 hρ1 hs h0 hT hUfin
    have PE := lldec1b_plancherel_grad hd hγ m ω M 0 hreg h3l (hg ω) (hg2 ω) hρ hρc hρs hρ0 hρ1
      hs h0 h1 hT
    rw [← hQ] at PE
    have PU := lldec1b_plancherel hd hγ ⟨M.nu, M.nu_pos⟩ m ω hUV.isOpen (hg ω) (hg2 ω)
      hρ hρc hρ0 hρ1 hs h0 h1 hT hUfin
    have PV (k : ℤ) (y) := lldec1b_plancherel hd hγ ⟨M.nu, M.nu_pos⟩ m ω hUV.isOpen (hg ω)
      (hg2 ω) hρ hρc hρ0 hρ1 hs h0 h1 hT (hVfin k y)
    simp only [← hw, ← hf] at PF PE PU PV
    set F : ℝ → ℝ := fun μ ↦ ∫ x in cube (0 : Vec d) l, ‖f μ x‖ ^ 2 with hF
    set E : ℝ → ℝ := fun μ ↦ ∫ x in cube (0 : Vec d) l,
      ((f μ x).re * (w μ x).re + (f μ x).im * (w μ x).im) with hE
    set S : ℝ → ℝ := fun μ ↦ ∑ k ∈ Finset.Ico k₀ l, ∑ y ∈ I k,
      (Bad k y).indicator (fun _ ↦ (1 : ℝ)) ω * ∫ x in V k y, ‖w μ x‖ ^ 2 with hS
    have hind (k : ℤ) (y) : 0 ≤ (Bad k y).indicator (fun _ ↦ (1 : ℝ)) ω :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hS0 (μ : ℝ) : 0 ≤ S μ := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (hind k y) (integral_nonneg fun _ ↦ sq_nonneg _)
    -- the sizes of the cells
    have hτ (k : ℤ) : 0 < diffusiveTime M k :=
      div_pos (zpow_pos three_pos _) (Annealed.sigmaBar M k).2
    have hstep (k : ℤ) : diffusiveTime M (k + 1) ≤ 18 * diffusiveTime M k := by
      have h := (htimes γ M hM hγt' k (k + 1) (by omega)).2.1.2
      rw [div_le_iff₀ (hτ k), show k + 1 - k = 1 by ring, zpow_one] at h
      linarith
    have hfar : δ * diffusiveTime M n' ≤ diffusiveTime M l := by
      have h := (htimes γ M hM hγt' n' l (by omega)).2.1.1
      rw [le_div_iff₀ (hτ n')] at h
      have h3 : (3 : ℝ) ^ J ≤ (3 : ℝ) ^ ((7 : ℝ) * ((l : ℝ) - n') / 4) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (J : ℝ) ≤ (l : ℝ) - n' := by exact_mod_cast (show (J : ℤ) ≤ l - n' by omega)
        have : (0 : ℝ) ≤ J := Nat.cast_nonneg _
        linarith
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (hτ n').le) h
    have h0I (k : ℤ) (hk : k ≤ l) : (0 : Fin d → ℤ) ∈ I k := by
      have h : (0 : Fin d → ℤ) ∈ cellIndex d k l := by
        change ((3 : ℝ) ^ k • fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) ∈
          openCubeSet (originCube d l)
        rw [mem_openCubeSet_originCube_iff]
        intro i
        have : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
        simpa using this
      rw [← hI k hk] at h
      exact h
    -- the energy and the bound at one frequency
    have hmemw (η : ℝ → ℝ) (hη : Continuous η) (hηc : HasCompactSupport η) (μ : ℝ) :
        MemLp (lldec1b_wHat hd hγ ⟨M.nu, M.nu_pos⟩ m ω (cube 0 l) ρ (g ω) η μ) 2
          (volume.restrict (cube (0 : Vec d) l)) := by
      have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) l)) :=
        isFiniteMeasure_restrict.2 hUfin
      refine (memLp_top_of_bound ((lldec1b_measurable_wHat hd hγ _ m ω hUV.isOpen
        hρ.continuous.measurable (hg ω) hη.measurable).comp
        measurable_prodMk_left).aestronglyMeasurable _ (ae_of_all _ fun x ↦
        lldec1b_norm_wHat_le hd hγ _ m ω (hρ.continuous.integrable_of_hasCompactSupport hρc)
          (hg2 ω) (hη.integrable_of_hasCompactSupport hηc) μ x)).mono_exponent le_top
    obtain ⟨hχ, hχc, hχ0⟩ := lldec1b_cutoff hs h0 hT
    have helm := fun μ : ℝ ↦ lldec1b_helmholtz hd hγ m M 0 hreg h3l hρ.continuous hρc hρs
      (hg ω) (hg2 ω) (χ := fun t ↦ χ₀ (t / T)) (hχ.of_le (by exact_mod_cast le_top)) hχc
      (hχ0.trans fun t ht ↦ (by positivity : 0 < T / 8).trans_le ht.1) μ
    have hE0 (μ : ℝ) : 0 ≤ E μ := by
      have hh := helm μ
      rw [← hQ] at hh
      obtain ⟨wr, wi, -, -, -, -, henergy⟩ := hh
      change M.nu * ((∫ x in cube (0 : Vec d) l, vecNormSq (wr.toH1Function.grad x)) +
        ∫ x in cube (0 : Vec d) l, vecNormSq (wi.toH1Function.grad x)) = E μ at henergy
      rw [← henergy]
      exact mul_nonneg M.nu_pos.le (add_nonneg (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
        (integral_nonneg fun _ ↦ vecNormSq_nonneg _))
    have hfreq (μ : ℝ) (hμ : R₁ / T < |μ| ∧ |μ| ≤ δ / diffusiveTime M k₀) :
        (∫ x in cube (0 : Vec d) l, ‖w μ x‖ ^ 2) ≤
          C₀ * ((T / R₁) ^ 2 * F μ + T / R₁ * E μ + S μ) := by
      have hμ0 : 0 < |μ| := (div_pos hR0 hT).trans hμ.1
      have hh := helm μ
      rw [← hQ] at hh
      obtain ⟨wr, wi, hwr, hwi, her, hei, henergy⟩ := hh
      change wr.toH1Function.toFun =ᵐ[volume.restrict (cube (0 : Vec d) l)]
        (fun x ↦ (w μ x).re) at hwr
      change wi.toH1Function.toFun =ᵐ[volume.restrict (cube (0 : Vec d) l)]
        (fun x ↦ (w μ x).im) at hwi
      change IsScalarForcedWeakSolution (coeffField M.nu m ω).toFun (cube (0 : Vec d) l)
        (fun x ↦ (f μ x).re + μ * (w μ x).im) wr.toH1Function at her
      change IsScalarForcedWeakSolution (coeffField M.nu m ω).toFun (cube (0 : Vec d) l)
        (fun x ↦ (f μ x).im - μ * (w μ x).re) wi.toH1Function at hei
      change M.nu * ((∫ x in cube (0 : Vec d) l, vecNormSq (wr.toH1Function.grad x)) +
        ∫ x in cube (0 : Vec d) l, vecNormSq (wi.toH1Function.grad x)) = E μ at henergy
      have hmw : MemLp (w μ) 2 (volume.restrict (cube (0 : Vec d) l)) :=
        hmemw _ hχ.continuous hχc μ
      have hmf : MemLp (f μ) 2 (volume.restrict (cube (0 : Vec d) l)) :=
        hmemw _ ((contDiff_infty_iff_deriv.1 hχ).2.continuous) hχc.deriv μ
      -- the scale of this frequency
      have hbig : 1 < |μ| * diffusiveTime M n' := by
        have h := hμ.1
        rw [div_lt_iff₀ hT] at h
        have h' := h.trans_le (mul_le_mul_of_nonneg_left hTR (abs_nonneg μ))
        refine lt_of_mul_lt_mul_left ?_ hR0.le
        linear_combination h'
      obtain ⟨k, hkk0, hkl, hlow, hup⟩ := lldec2b_exists_scale (τ := diffusiveTime M) hk0l
        (abs_nonneg μ) ((le_div_iff₀ (hτ k₀)).1 hμ.2)
        (show δ < |μ| * diffusiveTime M l by
          have h := mul_lt_mul_of_pos_left hbig hδ
          have h' := mul_le_mul_of_nonneg_left hfar (abs_nonneg μ)
          linear_combination h + h')
        fun k _ ↦ hstep k
      have hσ : 0 < sigmaBar M k := (Annealed.sigmaBar M k).2
      have em : |μ| * ((3 : ℝ) ^ k) ^ 2 / sigmaBar M k = |μ| * diffusiveTime M k := by
        rw [diffusiveTime, mul_div_assoc, ← zpow_natCast, ← zpow_mul, mul_comm k]
        rfl
      -- the data of the cells
      obtain ⟨hhC, hhs, hdr⟩ := lldec2b_drift M.nu γ (show k ≤ m by omega) hLTG
      set D : (Fin d → ℤ) → ℝ := fun y ↦
        d * (3 : ℝ) ^ (γ * k) * (lldec2b_weight γ k m (V k y) ω).toReal / sigmaBar M k with hD
      have hkI : k ∈ Finset.Icc k₀ l := Finset.mem_Icc.2 ⟨hkk0, hkl.le⟩
      have hc (y : Fin d → ℤ) : (0 : Vec d) + (3 : ℝ) ^ k • (fun i ↦ (y i : ℝ)) =
          latticePt k y := zero_add _
      have hcb (y) (hy : y ∈ I k) := hdr (latticePt k y)
        (lldec2b_weight γ k m (V k y) ω).toReal ENNReal.toReal_nonneg
        (ENNReal.ofReal_toReal (hcell k hkI y (hmemI k hkl.le y hy)).2.1).ge
      have hσD (y) : sigmaBar M k * D y =
          d * (3 : ℝ) ^ (γ * k) * (lldec2b_weight γ k m (V k y) ω).toReal :=
        mul_div_cancel₀ _ hσ.ne'
      have hMS (u : Vec d → ℝ) (hu : MemLp u 2 (volume.restrict (cube (0 : Vec d) l))) :
          MemScalarL2 (cube (0 : Vec d) l) u := hu
      have key := hdet 0 k l hkl.le (coeffField M.nu m ω).toFun
        (coeffField_isUniformlyElliptic M.nu_pos m ω hUV.isBoundedDomain.isBounded)
        _ hhC hhs (fun y ↦ Root.rootCutoffShift M.nu 1 (latticePt k y) k m ω)
        (fun y ↦ Root.rootCutoffShift_isSkew _ _ _ _ _ _) (sigmaBar M k) μ hσ
        (em ▸ hlow) (em ▸ hup) D (I k) (hI k hkl.le)
        (fun y hy ↦ by
          have h := hcell k hkI y (hmemI k hkl.le y hy)
          refine ⟨div_nonneg (mul_nonneg (mul_nonneg hd0.le (Real.rpow_nonneg zero_le_three _))
            ENNReal.toReal_nonneg) hσ.le, h.2.2, ?_⟩
          rw [hc]
          exact h.1)
        (fun y hy z hz i j ↦ by
          rw [hc] at hz
          exact ((hcb y hy).1 z hz i j).trans_eq (hσD y).symm)
        (fun y hy z hz i j n ↦ by
          rw [hc] at hz
          refine ((hcb y hy).2 z hz i j n).trans (mul_le_mul_of_nonneg_left ?_
            (zpow_nonneg zero_le_three _))
          rw [hσD, mul_assoc (d : ℝ)]
          exact le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg zero_le_three _)
            ENNReal.toReal_nonneg) hd1)
        (fun x ↦ (f μ x).re) (fun x ↦ (f μ x).im) (hMS _ hmf.re) (hMS _ hmf.im) wr wi
        (fun v ↦ (her.2 v).trans (integral_congr_ae (hwi.mono fun x hx ↦ by simp only [hx])))
        (fun v ↦ (hei.2 v).trans (integral_congr_ae (hwr.mono fun x hx ↦ by simp only [hx])))
      -- the norms
      have hsq {U' : Set (Vec d)} (hU' : U' ⊆ cube (0 : Vec d) l) {u : Vec d → ℂ}
          (hu : MemLp u 2 (volume.restrict (cube (0 : Vec d) l))) {a b : Vec d → ℝ}
          (ha : a =ᵐ[volume.restrict (cube (0 : Vec d) l)] fun x ↦ (u x).re)
          (hb : b =ᵐ[volume.restrict (cube (0 : Vec d) l)] fun x ↦ (u x).im) :
          (∫ x in U', a x ^ 2) + ∫ x in U', b x ^ 2 = ∫ x in U', ‖u x‖ ^ 2 := by
        have hm := hu.mono_measure (Measure.restrict_mono_set volume hU')
        have ha' : a =ᵐ[volume.restrict U'] fun x ↦ (u x).re :=
          ae_mono (Measure.restrict_mono_set volume hU') ha
        have hb' : b =ᵐ[volume.restrict U'] fun x ↦ (u x).im :=
          ae_mono (Measure.restrict_mono_set volume hU') hb
        have i1 : Integrable (fun x ↦ (u x).re ^ 2) (volume.restrict U') := hm.re.integrable_sq
        have i2 : Integrable (fun x ↦ (u x).im ^ 2) (volume.restrict U') := hm.im.integrable_sq
        have e1 : ∫ x in U', a x ^ 2 = ∫ x in U', (u x).re ^ 2 :=
          integral_congr_ae (ha'.mono fun x hx ↦ by simp only [hx])
        have e2 : ∫ x in U', b x ^ 2 = ∫ x in U', (u x).im ^ 2 :=
          integral_congr_ae (hb'.mono fun x hx ↦ by simp only [hx])
        rw [e1, e2, ← integral_add i1 i2]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        change (u x).re ^ 2 + (u x).im ^ 2 = ‖u x‖ ^ 2
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      have hfsq : (∫ x in cube (0 : Vec d) l, (f μ x).re ^ 2) +
          ∫ x in cube (0 : Vec d) l, (f μ x).im ^ 2 = F μ :=
        hsq subset_rfl hmf (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ rfl)
      -- the energy
      have hen (v : H10Function (cube (0 : Vec d) l)) (G' : Vec d → ℝ)
          (hv : IsScalarForcedWeakSolution (coeffField M.nu m ω).toFun (cube (0 : Vec d) l) G'
            v.toH1Function) :
          ∫ x in cube (0 : Vec d) l, vecDot (v.toH1Function.grad x)
              (matVecMul ((coeffField M.nu m ω).toFun x) (v.toH1Function.grad x)) =
            M.nu * ∫ x in cube (0 : Vec d) l, vecNormSq (v.toH1Function.grad x) := by
        rw [lldec1a_energy_identity m M hv, ← hv.2 v]
        simp only [vecDot_comm]
      rw [hsq subset_rfl hmw hwr hwi, hfsq, hen wr _ her, hen wi _ hei, ← mul_add, henergy] at key
      refine key.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) hC₀.le)
      · refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
        rw [← sq_abs μ, ← inv_pow]
        refine pow_le_pow_left₀ (inv_nonneg.2 (abs_nonneg _)) ?_ 2
        rw [← inv_div R₁ T]
        exact inv_anti₀ (div_pos hR0 hT) hμ.1.le
      · refine mul_le_mul_of_nonneg_right ?_ (hE0 μ)
        rw [← inv_div R₁ T]
        exact inv_anti₀ (div_pos hR0 hT) hμ.1.le
      · refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ ∑ y ∈ I k,
          (Bad k y).indicator (fun _ ↦ (1 : ℝ)) ω * ∫ x in V k y, ‖w μ x‖ ^ 2)
          (fun k _ ↦ Finset.sum_nonneg fun y _ ↦
            mul_nonneg (hind k y) (integral_nonneg fun _ ↦ sq_nonneg _))
          (Finset.mem_Ico.2 ⟨hkk0, hkl⟩))
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun y hy ↦ ?_
        split_ifs with hbad
        · have hmem : ω ∈ Bad k y := by
            have hW1 := (hcell k hkI y (hmemI k hkl.le y hy)).2.1
            change ENNReal.ofReal _ < lldec2b_weight γ k m (V k y) ω
            rw [← ENNReal.ofReal_toReal hW1]
            have hWpos : ε / (d * Ct * Real.sqrt γ) <
                (lldec2b_weight γ k m (V k y) ω).toReal := by
              have h3 : 0 ≤ (3 : ℝ) ^ (γ * k) := Real.rpow_nonneg zero_le_three _
              have ht := (htimes γ M hM hγt' k k le_rfl).2.2
              have hDle : D y ≤ d * (Ct * Real.sqrt γ) *
                  (lldec2b_weight γ k m (V k y) ω).toReal := by
                refine le_of_eq_of_le (by rw [hD]; ring : D y =
                  d * ((sigmaBar M k)⁻¹ * (3 : ℝ) ^ (γ * k)) *
                    (lldec2b_weight γ k m (V k y) ω).toReal) ?_
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hd0.le)
                  ENNReal.toReal_nonneg
              rw [div_lt_iff₀ (mul_pos (mul_pos hd0 hCt) (Real.sqrt_pos.2 hγ.1))]
              exact hbad.trans_le (hDle.trans_eq (by ring))
            exact (ENNReal.ofReal_lt_ofReal_iff ((div_pos hε (mul_pos (mul_pos hd0 hCt)
              (Real.sqrt_pos.2 hγ.1))).trans hWpos)).2 hWpos
          have hsub : V k y ⊆ cube (0 : Vec d) l := by
            have h := (cube_cellPartition hkl.le (0 : Vec d)).2.1 y (hmemI k hkl.le y hy)
            rwa [hc] at h
          rw [Set.indicator_of_mem hmem, one_mul, hc]
          exact (hsq hsub hmw hwr hwi).le
        · exact mul_nonneg (hind k y) (integral_nonneg fun _ ↦ sq_nonneg _)
    -- integration over the band
    have iF : Integrable F := PF.1
    have iE : Integrable E := PE.1
    have iyS (k : ℤ) (y) : Integrable fun μ ↦
        (Bad k y).indicator (fun _ ↦ (1 : ℝ)) ω * ∫ x in V k y, ‖w μ x‖ ^ 2 :=
      (PV k y).1.const_mul _
    have ikS (k : ℤ) : Integrable fun μ ↦ ∑ y ∈ I k,
        (Bad k y).indicator (fun _ ↦ (1 : ℝ)) ω * ∫ x in V k y, ‖w μ x‖ ^ 2 :=
      integrable_finsetSum _ fun y _ ↦ iyS k y
    have iS : Integrable S := integrable_finsetSum _ fun k _ ↦ ikS k
    have iFE : Integrable fun μ ↦ (T / R₁) ^ 2 * F μ + T / R₁ * E μ :=
      (iF.const_mul _).add (iE.const_mul _)
    have iR : Integrable fun μ ↦ C₀ * ((T / R₁) ^ 2 * F μ + T / R₁ * E μ + S μ) :=
      (iFE.add iS).const_mul _
    have hTR0 : 0 ≤ T / R₁ := (div_pos hT hR0).le
    have hSle : ∫ μ, S μ ≤ ∑ k ∈ Finset.Ico k₀ l, ∑ y ∈ I k,
        (Bad k y).indicator (fun _ ↦ (1 : ℝ)) ω *
          (2 * Real.pi * (2 ^ 2 * T * volume.real (V k y))) := by
      rw [hS, integral_finsetSum _ fun k _ ↦ ikS k]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [integral_finsetSum _ fun y _ ↦ iyS k y]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (PV k y).2 (hind k y)
    have hband : ∫ μ in {μ : ℝ | R₁ / T < |μ| ∧ |μ| ≤ δ / diffusiveTime M k₀},
        ∫ x in cube (0 : Vec d) l, ‖w μ x‖ ^ 2 ≤
        ∫ μ, C₀ * ((T / R₁) ^ 2 * F μ + T / R₁ * E μ + S μ) := by
      have hm : MeasurableSet {μ : ℝ | R₁ / T < |μ| ∧ |μ| ≤ δ / diffusiveTime M k₀} :=
        (measurableSet_lt measurable_const continuous_abs.measurable).inter
          (measurableSet_le continuous_abs.measurable measurable_const)
      refine (setIntegral_mono_on PU.1.integrableOn iR.integrableOn hm hfreq).trans
        (setIntegral_le_integral iR (ae_of_all _ fun μ ↦ ?_))
      exact mul_nonneg hC₀.le (add_nonneg (add_nonneg
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
        (mul_nonneg hTR0 (hE0 μ))) (hS0 μ))
    have htot : T⁻¹ * ∫ μ in {μ : ℝ | R₁ / T < |μ| ∧ |μ| ≤ δ / diffusiveTime M k₀},
        ∫ x in cube (0 : Vec d) l, ‖w μ x‖ ^ 2 ≤
        A + ∑ k ∈ Finset.Ico k₀ l, ∑ y ∈ I k,
          (Bad k y).indicator (fun _ ↦ (1 : ℝ)) ω * Bv k y := by
      rw [integral_const_mul, integral_add iFE iS,
        integral_add (iF.const_mul _) (iE.const_mul _), integral_const_mul,
        integral_const_mul] at hband
      refine (mul_le_mul_of_nonneg_left (hband.trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left PF.2 (sq_nonneg _))
          (mul_le_mul_of_nonneg_left PE.2 hTR0)) hSle) hC₀.le)) (inv_nonneg.2 hT.le)).trans ?_
      set Y := ∑ k ∈ Finset.Ico k₀ l, ∑ y ∈ I k,
        (Bad k y).indicator (fun _ ↦ (1 : ℝ)) ω * Bv k y with hY
      have eY : ∑ k ∈ Finset.Ico k₀ l, ∑ y ∈ I k,
          (Bad k y).indicator (fun _ ↦ (1 : ℝ)) ω *
            (2 * Real.pi * (2 ^ 2 * T * volume.real (V k y))) = T / C₀ * Y := by
        rw [hY, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hBv]
        field_simp
        ring
      rw [eY]
      set v := volume.real (cube (0 : Vec d) l) with hv
      have hv0 : 0 ≤ v := measureReal_nonneg
      have e : T⁻¹ * (C₀ * ((T / R₁) ^ 2 * (2 * Real.pi * (2 ^ 2 * v * Jχ / T)) +
          T / R₁ * (Real.pi * (2 ^ 2 * v)) + T / C₀ * Y)) =
          C₀ * (8 * Real.pi * Jχ) * v / R₁ * R₁⁻¹ + C₀ * (4 * Real.pi) * v / R₁ + Y := by
        field_simp
        ring
      rw [e, hA, hC₁]
      refine add_le_add ?_ le_rfl
      have h : C₀ * (8 * Real.pi * Jχ) * v / R₁ * R₁⁻¹ ≤ C₀ * (8 * Real.pi * Jχ) * v / R₁ :=
        mul_le_of_le_one_right (div_nonneg (mul_nonneg (mul_nonneg hC₀.le
          (mul_nonneg (by positivity) hJχ0)) hv0) hR0.le) (inv_le_one_of_one_le₀ hR₁)
      refine (add_le_add h le_rfl).trans_eq ?_
      ring
    have hterm (k : ℤ) (y) : 0 ≤ (Bad k y).indicator (fun _ ↦ (1 : ℝ)) ω * Bv k y :=
      mul_nonneg (hind k y) (hBv0 k y)
    refine (ENNReal.ofReal_le_ofReal htot).trans_eq ?_
    rw [ENNReal.ofReal_add hA0 (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun y _ ↦ hterm k y),
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Finset.sum_nonneg fun y _ ↦ hterm k y]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hterm k y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h : ω ∈ Bad k y <;> simp [h]
  -- the expectation
  refine (setLIntegral_mono hHm hpoint).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  set e : ℝ := Real.exp (-(c₁ / γ)) with he
  have htail (k : ℤ) (y) : M.P.toMeasure (Bad k y) ≤ ENNReal.ofReal e := by
    have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ.1
    have hq1 : 1 ≤ c₁ / γ := (one_le_div hγ.1).2 hγc
    have h := hW d M (by rw [hMγ]; linarith [hγ.2]) k m (latticePt k y) (c₁ / γ)
      (ε / (d * Ct * Real.sqrt γ)) hq1 (div_pos hε (mul_pos (mul_pos hd0 hCt) hsq))
    rw [hMγ] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hr : CW * Real.sqrt (c₁ / γ) / (ε / (d * Ct * Real.sqrt γ)) = Real.exp (-1) := by
      have hr0 : 0 ≤ ε / (Real.exp 1 * CW * (d * Ct)) := by
        have := Real.exp_pos 1
        positivity
      rw [Real.sqrt_div hc₁0.le, hc₁, Real.sqrt_sq hr0, Real.exp_neg]
      field_simp
    rw [hr, ← Real.exp_mul, he, neg_one_mul]
  have hcells (k : ℤ) (hk : k ≤ l) :
      ∑ y ∈ I k, volume.real (V k y) = volume.real (cube (0 : Vec d) l) := by
    have h := lldec2_integral_cells hk (0 : Vec d) (I k) (hI k hk) (f := fun _ ↦ (1 : ℝ))
      (integrableOn_const hUfin)
    simp only [setIntegral_const, smul_eq_mul, mul_one, zero_add] at h
    exact h.symm
  set v := volume.real (cube (0 : Vec d) l) with hv
  have hv0 : 0 ≤ v := measureReal_nonneg
  have hlayer (k : ℤ) (hk : k ∈ Finset.Ico k₀ l) :
      ∫⁻ ω, ∑ y ∈ I k, (Bad k y).indicator (fun _ ↦ ENNReal.ofReal (Bv k y)) ω
        ∂M.P.toMeasure ≤ ENNReal.ofReal (8 * Real.pi * C₀ * v * e) := by
    rw [lintegral_finsetSum _ fun y _ ↦ measurable_const.indicator (hBadm k y),
      ← hcells k (Finset.mem_Ico.1 hk).2.le, Finset.mul_sum, Finset.sum_mul,
      ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (hBv0 k y) (Real.exp_pos _).le]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [lintegral_indicator_const (hBadm k y), ENNReal.ofReal_mul (hBv0 k y)]
    exact mul_le_mul_right (htail k y) _
  have hsum : ∫⁻ ω, H ω ∂M.P.toMeasure ≤
      ENNReal.ofReal (A + K₀ / γ * (8 * Real.pi * C₀ * v * e)) := by
    have hX : 0 ≤ 8 * Real.pi * C₀ * v * e :=
      mul_nonneg (mul_nonneg (by positivity) hv0) (Real.exp_pos _).le
    have hm (k : ℤ) : Measurable fun ω ↦
        ∑ y ∈ I k, (Bad k y).indicator (fun _ ↦ ENNReal.ofReal (Bv k y)) ω :=
      Finset.measurable_sum _ fun y _ ↦ measurable_const.indicator (hBadm k y)
    simp only [hH]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum _ fun k _ ↦ hm k,
      ENNReal.ofReal_add hA0 (mul_nonneg (div_nonneg hK₀ hγ.1.le) hX)]
    refine add_le_add le_rfl ((Finset.sum_le_sum hlayer).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (div_nonneg hK₀ hγ.1.le)]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Int.card_Ico, le_div_iff₀ hγ.1, mul_comm]
    have e1 : (((l - k₀).toNat : ℕ) : ℝ) = (l : ℝ) - k₀ := by
      have : (((l - k₀).toNat : ℕ) : ℤ) = l - k₀ := by omega
      exact_mod_cast this
    rw [e1]
    exact hK
  refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
  set E' : ℝ := Real.exp (-(c₁ / 2 / γ)) with hE'
  have hexp : K₀ / γ * e ≤ K₀ * (2 / c₁) * E' := by
    have ee : e = E' * E' := by
      rw [he, hE', ← Real.exp_add]
      congr 1
      ring
    have hx : c₁ / 2 / γ * E' ≤ 1 := by
      have h := Real.add_one_le_exp (c₁ / 2 / γ)
      have h' : c₁ / 2 / γ ≤ Real.exp (c₁ / 2 / γ) := by linarith
      rw [hE', Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h'
    have h2 : E' / γ ≤ 2 / c₁ := by
      rw [le_div_iff₀ hc₁0]
      refine le_of_eq_of_le (b := 2 * (c₁ / 2 / γ * E')) (by ring) ?_
      linarith
    refine le_of_eq_of_le (b := K₀ * (E' / γ) * E') (by rw [ee]; ring) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hK₀) (Real.exp_pos _).le
  have hE0' : 0 ≤ E' := (Real.exp_pos _).le
  have hR' : 0 ≤ R₁⁻¹ := inv_nonneg.2 hR0.le
  have h1 : A = C₁ * R₁⁻¹ * v := by
    rw [hA, div_eq_mul_inv]
    ring
  have h2 : K₀ / γ * (8 * Real.pi * C₀ * v * e) ≤ C₂ * E' * v := by
    refine le_of_eq_of_le (b := 8 * Real.pi * C₀ * (K₀ / γ * e) * v) (by ring) ?_
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hexp
      (by positivity)).trans_eq (by rw [hC₂]; ring)) hv0
  refine (add_le_add h1.le h2).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hv0
  refine le_trans ?_ (le_of_eq (by ring : C₁ * R₁⁻¹ + C₂ * E' + (C₁ * E' + C₂ * R₁⁻¹) =
    (C₁ + C₂) * (R₁⁻¹ + E')))
  exact le_add_of_nonneg_right (add_nonneg (mul_nonneg hC₁0.le hE0') (mul_nonneg hC₂0 hR'))

end LagrangianIntermittency.Decay
