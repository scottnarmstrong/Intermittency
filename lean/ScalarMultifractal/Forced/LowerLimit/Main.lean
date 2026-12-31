module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import SpontaneousStochasticity.Interfaces.Energyform
import AnomalousScaling.TwoLevel.Defs.Box
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import QuenchedIntermittency.Common.Rates.BorelCantelli
import QuenchedIntermittency.Common.Rates.PowerMean
import QuenchedIntermittency.Zero.Limits.Bridge
import ScalarMultifractal.Forced.Exponents.Main
import ScalarMultifractal.Forced.LowerLimit.Event
import ScalarMultifractal.Forced.LowerLimit.Rates
import ScalarMultifractal.OrderOne.Validity.Main

/-!
# The lower rate of the mean gradients of the forced scalar (Lemma 13.5(b))

Source: `sections/14-forced.tex:127-130, 160`. Almost surely on `{μ_θ(U) > 0}`, for all real
`p ∈ [2, p_♭]` at once, the average of `|(∇θ)_Q|^p` over the cells `Q` of `U`, `N` scales smaller,
is at least `3^{N(ξ_p - ε)}` for large `N`. At one order and one level `∫ χ dμ_θ > η` this is
`forcedScalar_lowerBound` at the depth `k_N = ⌈(3/min(c₀,1)) log(N+3)⌉` and the Borel–Cantelli
lemma; `χ` is one smooth function with `{χ > 0} = U`.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency QuenchedIntermittency
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The probability of the bad event at the depth `k_N`. -/
private theorem exp_depth_le {c₀ : ℝ} (hc : 0 < c₀) (N : ℕ) :
    Real.exp (-(c₀ * Ninth.depth (min c₀ 1) N)) ≤ ((N : ℝ) + 3) ^ (-3 : ℝ) := by
  have hc' : 0 < min c₀ 1 := lt_min hc one_pos
  have hl : 0 ≤ Real.log ((N : ℝ) + 3) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have h1 := Ninth.depth_ge (c₀ := min c₀ 1) N
  have h2 : c₀ * (3 / min c₀ 1 * Real.log ((N : ℝ) + 3)) ≤ c₀ * Ninth.depth (min c₀ 1) N :=
    mul_le_mul_of_nonneg_left h1 hc.le
  have h3 : 3 * Real.log ((N : ℝ) + 3) ≤ c₀ * (3 / min c₀ 1 * Real.log ((N : ℝ) + 3)) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hl
    rw [← mul_div_assoc, le_div_iff₀ hc', mul_comm c₀]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  rw [Real.rpow_def_of_pos (by positivity)]
  exact Real.exp_le_exp.2 (by linarith only [h2, h3])

/-- **Lemma 13.5(b) (lower rate for the forced scalar)**, printed form. Let `c ≤ c_♭` and
`p_♭ = c (γh)^{-1/2}`. Let `θ` be the continuous version of the inviscid resolvent of `f` and `g^ν`
the viscous resolvents, both for the reversed shells, and let `μ_θ` be a random finite measure with
`∫ χ ν|∇θ^ν|² → ∫ χ dμ_θ` in probability as `ν ↓ 0`, for every `χ ∈ C_c^∞`. For every cube
`U = x + □_{m'}`, `x ∈ ℝ^d` (in particular `x ∈ 3^{m'-2} ℤ^d` as printed), almost surely on
`{μ_θ(U) > 0}`, for all real `p ∈ [2, p_♭]` at once,
`liminf_N N⁻¹ log₃ ⨍_{Q ∈ 𝒞_{m'-N}(U)} |(∇θ)_Q|^p ≥ ξ_p`. -/
theorem forcedScalar_lower_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ ∀ c ∈ Set.Ioc 0 cflat, ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ ξe : ℝ → ℝ,
      (∀ p ∈ Set.Icc 2 (c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))),
        IsInviscidExponent M p (ξe p)) →
      ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) →
      ∀ hf : MemLp f 2 volume, ∀ (θ : (ℤ → ShellField d) → Vec d → ℝ)
        (μθ : (ℤ → ShellField d) → Measure (Vec d))
        (g : {v : ℝ // 0 < v} → (ℤ → ShellField d) →
          Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
      (∀ᵐ ω ∂M.P.toMeasure, Continuous (θ ω) ∧ IsFiniteMeasure (μθ ω) ∧
        θ ω =ᵐ[volume] (inviscidResolvent hd hγ
        (ShellField.negateSequence ω) ⊤ lam (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ)) →
      (∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
        isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam (MemLp.toLp f (hf.restrict _)) (g ν ω)) →
      (∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
        TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (fun ω ↦ ∫ x, χ x ∂μθ ω)) →
      ∀ (x : Vec d) (m' : ℤ), ∀ᵐ ω ∂M.P.toMeasure, 0 < μθ ω (cube x m') →
        ∀ p ∈ Set.Icc 2 (c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))),
          ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, (3 : ℝ) ^ ((N : ℝ) * (ξe p - ε)) ≤
            cellAvg (cellIndex d (m' - N) m') (fun y ↦
              vecNorm (cubeFaceGrad (x + latticePt (m' - N) y) (m' - N) (θ ω)) ^ p) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨c₁, c₀, c₂, C₁, C₆, γ₁, hc₁, hc₀, hc₂, hC₁, -, hγ₁, hγ₁', H₁⟩ :=
    forcedScalar_lowerBound d hd cstar hcstar κ hκ
  obtain ⟨cE, CE, hcE, -, HE⟩ := forcedScalar_exponents d hd cstar hcstar κ hκ
  obtain ⟨γ₂, hγ₂, HV⟩ := OrderOne.Validity.exists_structureFn_valid d hd cstar hcstar
  refine ⟨min c₁ cE, lt_min hc₁ hcE, fun c hc ↦ ?_⟩
  obtain ⟨γ₃, γ₄, hγ₄, hγ₄', -, HE⟩ := HE c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ (hγ₄.trans_le hγ₄')),
    (min_le_left _ _).trans hγ₁', ?_⟩
  intro γ hγ hle M hM hrot ξe hξe lam hlam f hfc hf0 hf θ μθ g hθ hg hlim x m'
  simp only [le_min_iff] at hle
  set P : ℝ := c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) with hP
  have hh0 : (0 : ℝ) ≤ blockLength κ γ := by
    exact_mod_cast (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)) :
      (0 : ℤ) ≤ blockLength κ γ)
  have hPle : P ≤ c₁ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (hc.2.trans (min_le_left _ _))
      (Real.rpow_nonneg (mul_nonneg hγ.1.le hh0) _)
  obtain ⟨ξ', hiff, hconv', -⟩ := (HE γ hγ.1 hle.2.2).2 M hM hrot
  have hconv : ConvexOn ℝ (Set.Icc 2 P) ξe := hconv'.congr fun p hp ↦
    ((hiff p hp _).1 (hξe p hp)).symm
  -- one test function which is positive exactly on the cube
  obtain ⟨χ, hχU, hχ, hχ01⟩ := (TwoLevel.isBox_cube x m').isDomain.1.exists_contDiff_support_eq
    (n := ⊤)
  have h01 (y : Vec d) := hχ01 ⟨y, rfl⟩
  have hχs : HasCompactSupport χ := by
    rw [HasCompactSupport, tsupport, hχU]
    exact (TwoLevel.isBox_cube x m').isBounded.isCompact_closure
  have hχle (y : Vec d) : χ y ≤ (cube x m').indicator 1 y := by
    by_cases hy : y ∈ cube x m'
    · rw [Set.indicator_of_mem hy]; exact (h01 y).2
    · have h0 : χ y = 0 := Function.notMem_support.1 (by rwa [hχU])
      rw [Set.indicator_of_notMem hy, h0]
  let F : (ℤ → ShellField d) → ℝ → ℕ → ℝ := fun ω p N ↦ cellAvg (cellIndex d (m' - N) m') fun y ↦
    vecNorm (cubeFaceGrad (x + latticePt (m' - N) y) (m' - N) (θ ω)) ^ p
  have he' : vecNorm (Pi.single 0 1 : Vec d) = 1 := by simp [vecNorm]
  -- one order and one level
  have hone (p : ℝ) (hp : p ∈ Set.Icc 2 P) (i : ℕ) : ∀ᵐ ω ∂M.P.toMeasure, 1 / ((i : ℝ) + 1) <
    ∫ y, χ y ∂μθ ω →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (3 : ℝ) ^ ((N : ℝ) * (ξe p - ε)) ≤ F ω p N := by
    have hη : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have hp0 : 0 < p := by linarith only [hp.1]
    set η := 1 / ((i : ℝ) + 1)
    set A : ℝ := c₂ ^ p * (Real.sqrt γ * (3 : ℝ) ^ (-((d + γ) * m')) * η) ^ (p / 2)
    have hA : 0 < A := by have := Real.sqrt_pos.2 hγ.1; positivity
    obtain ⟨k₁, H₁⟩ := H₁ γ hγ hle.1 m' η lam hη hlam f hfc hf0 hf
    have H₁ := H₁ M hM hrot p hp.1 (hp.2.trans hPle) θ μθ g (hθ.mono fun ω h ↦ ⟨h.1, h.2.2⟩) hg x χ
      hχ.continuous hχs hχle
      (hlim χ hχ hχs)
    set kin : ℤ := max 2 ⌈C₆ * p / blockLength κ γ⌉ * blockLength κ γ + 2
    have hc' : 0 < min c₀ 1 := lt_min hc₀ one_pos
    obtain ⟨N₀, hN₀⟩ :=
      eventually_atTop.1 (((Ninth.tendsto_depth hc').eventually_ge_atTop (k₁ : ℝ)).and
      ((Ninth.eventually_depth_le hc' kin).and (Ninth.eventually_depth_le hc' 0)))
    have hk (N : ℕ) (hN : N₀ ≤ N) : (k₁ : ℤ) ≤ Ninth.depth (min c₀ 1) N ∧
        Ninth.depth (min c₀ 1) N ≤ m' - (m' - N) - kin ∧ Ninth.depth (min c₀ 1) N ≤ N := by
      obtain ⟨h1, h2, h3⟩ := hN₀ N hN
      have h2 : Ninth.depth (min c₀ 1) N + 2 + kin ≤ N := by exact_mod_cast h2
      have h3 : Ninth.depth (min c₀ 1) N + 2 + 0 ≤ N := by exact_mod_cast h3
      exact ⟨by exact_mod_cast h1, by omega, by omega⟩
    choose! G hG HG using fun (N : ℕ) (hN : N₀ ≤ N) ↦ H₁ (m' - N) (Ninth.depth (min c₀ 1) N)
      (hk N hN).1 (hk N hN).2.1
      (by have := (hk N hN).2.2; omega)
    have hS := (HV γ hγ.1 hle.2.1 M hM hrot _ he' p hp0).2
    let S : ℕ → ℝ :=
      fun k ↦ (inviscidStructureFn M (Pi.single 0 1) p ((k : ℤ) + 2) (by omega)).toReal
    have hSeq (a b : ℤ) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a = b) :
        inviscidStructureFn M (Pi.single 0 1) p a ha = inviscidStructureFn M (Pi.single 0 1)
          p b hb := by
      subst h; rfl
    have hrate : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (3 : ℝ) ^ ((N : ℝ) * (ξe p - ε)) ≤
        A * S (N - Ninth.depth (min c₀ 1) N).toNat := fun ε hε ↦
      eventually_rpow_le_mul_depth hA (fun k ↦
        ENNReal.toReal_pos (hS _ (by omega)).2.1.ne' (hS _ (by omega)).2.2.ne) hc'
        (min_le_right _ _) (Zero.qizero_tendsto_real_of_logRate (hξe p hp _ he')) hε
    filter_upwards [Common.qicommon_ae_eventually_notMem_poly M.P.toMeasure (by
      norm_num : (1 : ℝ) < 3) C₁
      (eventually_atTop.2 ⟨N₀, fun N hN ↦ (hG N hN).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (exp_depth_le hc₀ N) (zero_le_one.trans hC₁)))⟩)] with ω
          hω hηω ε hε
    filter_upwards [hω, hrate ε hε, eventually_ge_atTop N₀] with N h1 h2 hN
    have h3 := HG N hN ω (Set.notMem_compl_iff.1 h1) hηω _ he'
    have hkN := (hk N hN).2.2
    have hN2 : 2 ≤ m' - Ninth.depth (min c₀ 1) N + 2 - (m' - N) := by omega
    have hF0 : 0 ≤ F ω p N :=
      div_nonneg (finsum_nonneg fun y ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _)
        (Nat.cast_nonneg _)
    rw [hSeq _ (((N - Ninth.depth (min c₀ 1) N).toNat : ℤ) + 2) hN2 (by omega) (by omega),
      ← ENNReal.ofReal_toReal (hS _ (by omega)).2.2.ne, ← ENNReal.ofReal_mul hA.le,
      ENNReal.ofReal_le_ofReal_iff hF0] at h3
    exact h2.trans h3
  -- all orders and levels
  have hcount : (Set.Icc 2 P ∩ {p : ℝ | p = P ∨ ∃ q : ℚ, p = q}).Countable := by
    refine Set.Countable.mono Set.inter_subset_right (((Set.countable_singleton P).union
      (Set.countable_range ((↑) : ℚ → ℝ))).mono ?_)
    rintro p (rfl | ⟨q, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨q, rfl⟩
  filter_upwards [(ae_ball_iff hcount).2 fun p hp ↦ ae_all_iff.2 (hone p hp.1), hθ] with ω hω
    ⟨_, hfin, _⟩ hpos p hp ε hε
  have hχint : Integrable χ (μθ ω) := hχ.continuous.integrable_of_hasCompactSupport hχs
  have hI : 0 < ∫ y, χ y ∂μθ ω := by
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ (h01 y).1) hχint, hχU]
    exact hpos
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hI
  have h := lower_rate_of_rat hconv (F := F ω)
    (fun r p hr hrp N ↦ Common.qicommon_cellAvg_rpow_le _ _
    (fun y ↦ Book.Ch02.vecNorm_nonneg _) hr hrp) (fun p hp hq ↦ hω p ⟨hp, hq⟩ i hi) p hp ε hε
  rw [← Nat.map_cast_int_atTop, eventually_map]
  filter_upwards [h] with N hN
  exact_mod_cast hN

/-- **Lemma 13.5(b) on the cells of scale `-N`**, for one sample: the form of the hypothesis of
`eventually_rpow_le_window_increment`. -/
theorem lower_rate_cells_of_printed {x : Vec d} {m' : ℤ} {u : Vec d → ℝ} {p a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, (3 : ℝ) ^ ((N : ℝ) * (a - ε)) ≤
      cellAvg (cellIndex d (m' - N) m') fun y ↦
        vecNorm (cubeFaceGrad (x + latticePt (m' - N) y) (m' - N) u) ^ p) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℤ in atTop, (3 : ℝ) ^ ((N : ℝ) * (a - ε)) ≤
      cellAvg (cellIndex d (-N) m') fun y ↦ vecNorm (cubeFaceGrad (x + latticePt (-N) y) (-N) u) ^
        p := by
  let F : ℤ → ℝ := fun n ↦ cellAvg (cellIndex d n m') fun y ↦
    vecNorm (cubeFaceGrad (x + latticePt n y) n u) ^ p
  intro ε hε
  filter_upwards [lower_rate_shift (F := fun N ↦ F (m' - N)) m' h ε hε] with N hN
  rwa [sub_add_cancel_right] at hN

end ScalarMultifractal.Forced
