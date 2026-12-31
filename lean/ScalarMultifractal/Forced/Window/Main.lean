module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Weighted.Leaf.Sample
import IntermittentField.Exponents.Conventions.Frob.Pos
import IntermittentField.Ext.Join.StructureLimit
import IntermittentField.Ext.Local.WindowSup
import IntermittentField.Inviscid.Bridge.Diffusivity
import QuenchedIntermittency.Moments.Window.Spatial.Cells
import ScalarMultifractal.Forced.Limit.FaceGrad
import ScalarMultifractal.Forced.Limit.Main
import ScalarMultifractal.Forced.Resolvent.Basic
import ScalarMultifractal.Forced.Window.Pathwise
import SpontaneousStochasticity.Shell.Actions

/-!
# Windows of the forced scalar (Lemma 13.4)

Source: `sections/14-forced.tex:92-104`. For a window `w = (Id, x, l)`, `x ∈ 3^{l-2} ℤ^d`, a scale
`n ≤ l - 2` and `p ∈ [2, p_*]`, the mean of the average of `|(∇θ)_Q|^p` over the cells `Q` of scale
`n` of the inner cube `x + □_{l-2}` is at most `C^p (Φ⁺_l)^p 𝒮⁰_p(l - n)`,
`Φ⁺_l = 3^{-l} λ⁻¹ ‖f‖_∞ + C_δ C √γ 3^{(1-γ)l} ‖f‖_∞`. The bound for one sample and one viscosity is
`viscousResolvent_window_moment_le`; (M2) of *The intermittent field* with the infinite top bounds
the mean of its right side by `𝒮^ν_p(l; n)`, and `ν ↓ 0` by Fatou's lemma. The scalar is formed with
the reversed shells, whose law is that of the shells.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
  LagrangianIntermittency
open QuenchedIntermittency.Moments SpontaneousStochasticity
  SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

/-- The mean of the right side of the bound for one sample, at one viscosity. -/
private theorem lintegral_sum_iSup_maximal_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C Cδ c γ₀ : ℝ, 1 ≤ C ∧ 1 ≤ Cδ ∧ 0 < c ∧ 0 < γ₀ ∧ ∀ {γ p : ℝ}, 0 < γ → γ ≤ γ₀ → 2 ≤ p →
      p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (w : Window d) (hn : n + 2 ≤ w.scale),
        Measurable (fun ω ↦ ∑ a : Fin d, ⨆ (l : ℤ) (_ : w.scale ≤ l),
          maximalObservable (sigmaBar M) Cδ n (Pi.single a 1) p w (coeffField M.nu l ω)) ∧
        (molecularRatio M.nu γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ → ∀ e' : Vec d,
          vecNorm e' = 1 →
          ∫⁻ ω, ∑ a : Fin d, ⨆ (l : ℤ) (_ : w.scale ≤ l),
          maximalObservable (sigmaBar M) Cδ n (Pi.single a 1) p w (coeffField M.nu l ω)
            ∂M.P.toMeasure ≤
          ENNReal.ofReal (d * (C ^ p * (d : ℝ) ^ (p / 2))) * structureFn M e' p w.scale n hn) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, Cδ, hCδ, H⟩ := exlocal_sup_window d hd hcstar hκ
  obtain ⟨c, hc, γ₀, hγ₀, H⟩ := H Cδ le_rfl
  refine ⟨C, Cδ, c, γ₀, hC, hCδ, hc.1, hγ₀.1, fun {γ p} hγ hle hp hpc M hM hrot n w hn ↦ ?_⟩
  have hC0 : (0 : ℝ) ≤ C := zero_le_one.trans hC
  have hm (a : Fin d) : Measurable fun ω ↦ ⨆ (l : ℤ) (_ : w.scale ≤ l),
      maximalObservable (sigmaBar M) Cδ n (Pi.single a 1) p w (coeffField M.nu l ω) :=
    .iSup fun l ↦ .iSup fun _ ↦ measurable_maximalObservable M.nu_pos _ Cδ _ hn
      (zero_le_two.trans hp)
      (fun ω ↦ (continuous_coeffField M.nu l ω).matrix_elem) (fun ω ↦ coeffField_add_swap M.nu l ω)
      fun x _ i j ↦ (measurable_apply_entry x i j).comp (measurable_coeffField M.nu l)
  refine ⟨Finset.measurable_fun_sum _ fun a _ ↦ hm a, fun hmol e' he' ↦ ?_⟩
  rw [lintegral_finsetSum _ fun a _ ↦ hm a]
  have hone (a : Fin d) : vecNorm (Pi.single a 1 : Vec d) = 1 := by
    have h := PiLp.norm_single (p := 2) (β := fun _ : Fin d ↦ ℝ) a (1 : ℝ)
    rwa [norm_one] at h
  refine (Finset.sum_le_sum fun a _ ↦ (H ⟨hγ, hle, hp, hpc⟩ M hM hrot n hmol _ (hone a) w hn).trans
    (mul_le_mul' le_rfl ((exconv_frob M hrot he' (hone a) hp hn).1.trans
      (exconv_frob M hrot he' (hone a) hp hn).2))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by positivity)]
  ring

/-- **Lemma 13.4 (windows of the forced scalar).** `θ` is the continuous version of the inviscid
resolvent of `f` for the reversed shells. For every window with inner cube `3^{l-2} y + □_{l-2}`,
every `n ≤ l - 2` and every `2 ≤ p ≤ p_* = c_w (γh)^{-1/2}`, the mean of the cell average of
`|(∇θ)_Q|^p` is at most `C^p (Φ⁺_l)^p 𝒮⁰_p(l - n)`. -/
theorem forcedScalar_window_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ C Cδ cw : ℝ, 1 ≤ C ∧ 1 ≤ Cδ ∧ 0 < cw ∧ ∃ γ0 : ℝ, 0 < γ0 ∧ γ0 ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ0 → ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ p : ℝ, 2 ≤ p → p ≤ cw * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ lam : ℝ, 0 < lam → ∀ f : Vec d → ℝ, Continuous f → Tendsto f (cocompact (Vec d)) (𝓝 0) →
      ∀ hf : MemLp f 2 volume, ∀ θ : (ℤ → ShellField d) → Vec d → ℝ,
      (∀ᵐ ω ∂M.P.toMeasure, Continuous (θ ω) ∧ θ ω =ᵐ[volume] (inviscidResolvent hd hγ
        (ShellField.negateSequence ω) ⊤ lam (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ)) →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (n l : ℤ) (hn : n + 2 ≤ l) (y : Fin d → ℤ),
        ∫⁻ ω, ENNReal.ofReal
          (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt (l - 2) y) (l - 2)}
            fun z ↦ vecNorm (cubeFaceGrad (latticePt n z) n (θ ω)) ^ p) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C ^ p * ((3 : ℝ) ^ (-l) * lam⁻¹ * (⨆ x, |f x|) +
              Cδ * (C * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * l) * ⨆ x, |f x|)) ^ p) *
            inviscidStructureFn M e' p (l - n) (by omega) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₁, Cδ, cw, γ₁, hC₁, hCδ, hcw, hγ₁, H₁⟩ := lintegral_sum_iSup_maximal_le d hd cstar
    hcstar κ hκ
  obtain ⟨CF, γ₂, hCF, hγ₂, H₂⟩ := viscousResolvent_window_moment_le d hd hcstar.1
  obtain ⟨γ₃, hγ₃, hγ₃', H₃⟩ := ae_tendstoLocallyUniformly_viscousResolvent d hd cstar hcstar.1
  obtain ⟨γ₄, hγ₄, H₄⟩ := exjoin_structure_limit d hd cstar hcstar
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  refine ⟨max CF (d * d * C₁ * d), Cδ, cw, le_max_of_le_right ?_, hCδ, hcw,
    min (min γ₁ γ₂) (min γ₃ γ₄),
    lt_min (lt_min hγ₁ hγ₂)
      (lt_min hγ₃ hγ₄), ((min_le_right _ _).trans (min_le_left _ _)).trans hγ₃', ?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 hd1) hC₁) hd1
  intro γ hγ hle M hM hrot p hp hpc lam hlam f hfc hf0 hf θ hθ e' he' n l hn y
  simp only [le_min_iff] at hle
  set C := max CF (d * d * C₁ * d) with hC
  set c := ⨆ x, |f x| with hc
  have hc0 : 0 ≤ c := Real.iSup_nonneg fun x ↦ abs_nonneg _
  have hfb : BddAbove (Set.range fun x ↦ |f x|) := by
    obtain ⟨B, hB⟩ :=
      (⟨⟨f, hfc⟩, hf0⟩ : ZeroAtInftyContinuousMap (Vec d) ℝ).isBounded_range.exists_norm_le
    exact ⟨B, by rintro _ ⟨x, rfl⟩; exact hB _ ⟨x, rfl⟩⟩
  let f2 := MemLp.toLp f (hf.restrict (Set.univ : Set (Vec d)))
  have hf2 : ∀ᵐ x, |f2 x| ≤ c := by
    have h : f2 =ᵐ[volume] f := by
      simpa only [Measure.restrict_univ] using
        MemLp.coeFn_toLp (hf.restrict (Set.univ : Set (Vec d)))
    filter_upwards [h] with x hx
    rw [hx]
    exact le_ciSup hfb x
  have hP := ivbridge_shellLaw M hM hcstar.1
  let w : Window d := ⟨1, latticePt (l - 2) y, l, y, rfl⟩
  let A : (Vec d → ℝ) → ℝ≥0∞ := fun v ↦ ENNReal.ofReal
    (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt (l - 2) y) (l - 2)}
      fun z ↦ vecNorm (cubeFaceGrad (latticePt n z) n v) ^ p)
  -- a sequence of viscosities
  let ν : ℕ → {v : ℝ // 0 < v} := fun k ↦ ⟨1 / ((k : ℝ) + 1), Nat.one_div_pos_of_nat⟩
  have hν0 : Tendsto (fun k ↦ (ν k : ℝ)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hν : Tendsto (fun k ↦ (ν k : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hν0, .of_forall fun k ↦ (ν k).2⟩
  let Mk : ℕ → ABKModel d := fun k ↦ { M with nu := (ν k).1, nu_pos := (ν k).2 }
  have hmol : ∀ᶠ k in atTop, molecularRatio (ν k) γ cstar (n + 2) ≤ (blockLength κ γ : ℝ)⁻¹ := by
    have hh0 : (0 : ℤ) ≤ blockLength κ γ :=
      Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _))
    have hh : (0 : ℝ) < blockLength κ γ := by
      refine lt_of_le_of_ne (by exact_mod_cast hh0) fun h ↦ ?_
      rw [← h, mul_zero, Real.zero_rpow (by norm_num), mul_zero] at hpc
      linarith only [hp, hpc]
    have ht : Tendsto (fun k ↦ molecularRatio (ν k) γ cstar (n + 2)) atTop (𝓝 0) := by
      have h := ((hν0.pow 2).mul_const γ).div_const (cstar * (3 : ℝ) ^ (2 * γ * ((n + 2 : ℤ) : ℝ)))
      simpa only [molecularRatio, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        zero_div] using h
    exact ht.eventually_le_const (inv_pos.2 hh)
  set S : ℕ → (ℤ → ShellField d) → ℝ≥0∞ := fun k ω ↦ ∑ a : Fin d, ⨆ (l' : ℤ) (_ : l ≤ l'),
    maximalObservable (sigmaBar (Mk k)) Cδ n (Pi.single a 1) p w (coeffField (ν k) l' ω)
  set Φ := (3 : ℝ) ^ (-l) * (lam⁻¹ * c) + Cδ *
    (CF * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * (l : ℝ)) * c) with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  -- one sample: `θ` for the reversed shells is the limit of the viscous resolvents
  have hneg := Shell.measurePreserving_negate hP
  have hpath : ∀ᵐ ω ∂M.P.toMeasure, A (θ ω) ≤
      liminf (fun k ↦ ENNReal.ofReal ((d * Φ) ^ p) * S k (ShellField.negateSequence ω)) atTop := by
    filter_upwards [hneg.quasiMeasurePreserving.ae (H₃ γ hγ hle.2.1 M.P hP), hθ] with ω
      ⟨hω, h₃⟩ ⟨hθc, hθe⟩
    obtain ⟨θ₀, v, hθ₀, hθ₀e, -, hv, hlim, -⟩ := h₃ lam hlam f hfc hf0 hf
    have hθθ : θ ω = θ₀ :=
      Continuous.ae_eq_iff_eq volume hθc hθ₀ |>.1 (hθe.trans hθ₀e.symm)
    have hA : Tendsto (fun k ↦ A (v (ν k))) atTop (𝓝 (A θ₀)) := by
      obtain ⟨z₀, hz₀⟩ := qiwinB2_centre_lattice w hn
      have hA' (g : Vec d → ℝ) : A g = _ := congrArg ENNReal.ofReal
        (qiwinB2_cellAvg_eq w hz₀ fun z ↦ vecNorm (cubeFaceGrad (latticePt n z) n g) ^ p)
      simp only [hA', finsum_mem_eq_finite_toFinset_sum _
        (finite_cellIndex_window (d := d) (show n ≤ w.scale - 2 from by change n ≤ l - 2; omega))]
      refine (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_finsetSum _ fun z _ ↦
        Tendsto.rpow_const ?_ (.inr (by linarith only [hp]))).div_const _)
      have h :=
        (tendsto_cubeFaceGrad (eventually_mem_nhdsWithin.mono fun x hx ↦ (hv ⟨x, hx⟩).1) hθ₀ hlim
        (latticePt n (z + z₀)) n).comp hν
      exact ((PiLp.continuous_toLp 2 _).norm.tendsto _).comp h
    rw [hθθ, ← hA.liminf_eq]
    refine liminf_le_liminf (.of_forall fun k ↦ ?_)
    obtain ⟨u, hu, -⟩ := existsUnique_viscousResolvent hd hγ ⟨_, hω⟩ (ν k) hlam f2
    exact H₂ (Mk k) hM hle.1.2 hγ ⟨_, hω⟩ hlam hc0 f2 hf2 u hu (v (ν k))
      (hv (ν k)).1 ((hv (ν k)).2.2 u hu) w rfl
      (zero_le_one.trans hCδ) (one_le_two.trans hp) hn
  -- the means
  have hconst : (d * Φ) ^ p * (d * (C₁ ^ p * (d : ℝ) ^ (p / 2))) ≤
      C ^ p * ((3 : ℝ) ^ (-l) * lam⁻¹ * c + Cδ * (C * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * l) * c)) ^
        p := by
    have hC₁0 : 0 ≤ C₁ := zero_le_one.trans hC₁
    have h1 : (d : ℝ) ≤ (d : ℝ) ^ p := Real.self_le_rpow_of_one_le hd1 (one_le_two.trans hp)
    have h2 : (d : ℝ) ^ (p / 2) ≤ (d : ℝ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le hd1 (by linarith only [hp])
    calc _ ≤ (d * Φ) ^ p * ((d : ℝ) ^ p * (C₁ ^ p * (d : ℝ) ^ p)) := by gcongr
      _ = (d * d * C₁ * d) ^ p * Φ ^ p := by
        rw [Real.mul_rpow (by positivity) hΦ0, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hC₁0, Real.mul_rpow (by positivity) (by positivity)]
        ring
      _ ≤ _ := by
        rw [hΦ, ← mul_assoc]
        gcongr
        · exact le_max_right _ _
        · exact le_max_left _ _
  have hSk (k : ℕ) := H₁ hγ.1 hle.1.1 hp hpc (Mk k) hM hrot n w hn
  have hSm (k : ℕ) : Measurable (S k) := (hSk k).1
  have hint : ∀ᶠ k in atTop, ∫⁻ ω, ENNReal.ofReal ((d * Φ) ^ p) * S k (ShellField.negateSequence ω)
    ∂M.P.toMeasure ≤
      ENNReal.ofReal
        (C ^ p * ((3 : ℝ) ^ (-l) * lam⁻¹ * c + Cδ * (C * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * l) * c))
        ^ p) *
        structureFn (Mk k) e' p l n hn := by
    filter_upwards [hmol] with k hk
    have hSn : Measurable fun ω ↦ S k (ShellField.negateSequence ω) := (hSm k).comp hneg.measurable
    rw [lintegral_const_mul _ hSn, hneg.lintegral_comp (hSm k)]
    refine (mul_le_mul' le_rfl ((hSk k).2 hk e' he')).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hconst) le_rfl
  have hS : Tendsto (fun k ↦ structureFn (Mk k) e' p l n hn) atTop
      (𝓝 (inviscidStructureFn M e' p (l - n) (by omega))) :=
    (H₄ γ hγ.1 hle.2.2 M hM hrot e' he' p (by linarith only [hp]) l n hn).comp
      (tendsto_comap_iff.2 hν)
  calc ∫⁻ ω, A (θ ω) ∂M.P.toMeasure ≤
        ∫⁻ ω, liminf (fun k ↦ ENNReal.ofReal ((d * Φ) ^ p) *
          S k (ShellField.negateSequence ω)) atTop
          ∂M.P.toMeasure :=
        lintegral_mono_ae hpath
    _ ≤ liminf (fun k ↦ ∫⁻ ω, ENNReal.ofReal ((d * Φ) ^ p) * S k (ShellField.negateSequence ω)
          ∂M.P.toMeasure) atTop :=
        lintegral_liminf_le fun k ↦ (hSm k).comp hneg.measurable |>.const_mul _
    _ ≤ liminf (fun k ↦ ENNReal.ofReal (C ^ p * ((3 : ℝ) ^ (-l) * lam⁻¹ * c +
          Cδ * (C * Real.sqrt γ * (3 : ℝ) ^ ((1 - γ) * l) * c)) ^ p) *
            structureFn (Mk k) e' p l n hn) atTop :=
        liminf_le_liminf hint
    _ = _ := (ENNReal.Tendsto.const_mul hS (.inr ENNReal.ofReal_ne_top)).liminf_eq

end ScalarMultifractal.Forced
