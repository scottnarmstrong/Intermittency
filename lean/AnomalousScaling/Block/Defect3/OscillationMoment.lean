module

public import AnomalousScaling.Block.Defect3.AffineSolution
public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AnomalousScaling.Block.Defect3.Oscillation
import AnomalousScaling.Block.Defect3.Energy
import AnomalousScaling.Block.Defect3.EnergyMoment
import AnomalousScaling.Block.Defect3.Affine
import AnomalousScaling.Block.Defect3.OscillationMeasurable
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import AnomalousScaling.Prelim.Defs.Error
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import AnomalousScaling.Block.Defect12.Setup
import AnomalousScaling.LocalStability.Est.Moments
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Proof.Recurrence.Parameters

/-!
# Moments for the affine-correction oscillation

The clipped gradient envelope and the shifted-cutoff comparison error give
the oscillation bound of AZ (e.blk.osc).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open AnomalousScaling.FirstOrder AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.Block

/-- Change the diffusivity normalization when the diffusivities differ by at most four. -/
theorem blk_oscillation_energy_change {d : ℕ} {σ τ ν : ℝ} {U : Set (Vec d)}
    {G : Vec d → Vec d} (hσ : 0 < σ) (hτ : 0 < τ) (h : τ ≤ 4 * σ) :
    foEnergy σ ν U G ≤ 2 * foEnergy τ ν U G := by
  have hs : Real.sqrt τ ≤ 2 * Real.sqrt σ := by
    calc
      Real.sqrt τ ≤ Real.sqrt (4 * σ) := Real.sqrt_le_sqrt h
      _ = 2 * Real.sqrt σ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  have hi : (Real.sqrt σ)⁻¹ ≤ 2 * (Real.sqrt τ)⁻¹ := by
    simpa only [div_eq_mul_inv, one_mul] using
      (div_le_div_iff₀ (Real.sqrt_pos.2 hσ) (Real.sqrt_pos.2 hτ)).2
        (show 1 * Real.sqrt τ ≤ 2 * Real.sqrt σ by rwa [one_mul])
  unfold foEnergy
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hi
    (mul_nonneg (Real.sqrt_nonneg ν) (normalizedL2On_nonneg U (fun y ↦ vecNorm (G y))))

private theorem blk_oscillation_norm_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q a : ℝ} (hq : 1 ≤ q) (I : Finset ι) (G : ι → Ω → ℝ)
    (hG : ∀ t ∈ I, eLpNorm (G t) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal a) :
    eLpNorm (fun ω ↦ ∑ t ∈ I, G t ω) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (I.card * a) := by
  calc
    _ ≤ ∑ t ∈ I, eLpNorm (G t) (ENNReal.ofReal q) μ := by
      rw [show (fun ω ↦ ∑ t ∈ I, G t ω) = ∑ t ∈ I, G t from
        funext fun ω ↦ (Finset.sum_apply ω I G).symm]
      exact eLpNorm_sum_le (ENNReal.one_le_ofReal.2 hq)
    _ ≤ ∑ _t ∈ I, ENNReal.ofReal a := Finset.sum_le_sum hG
    _ = _ := by simp [ENNReal.ofReal_mul]

private theorem blk_oscillation_scale_bounds {A γ p : ℝ} {g : ℕ}
    (hA : 0 < A) (hγ : 0 < γ) (hp : 0 < p) (h : p * γ * (2 + (g : ℝ)) ^ 2 ≤ 1 / (4 * A)) :
    A * p * γ ≤ 1 / 4 ∧ Real.sqrt (A * p * γ) * (2 + (g : ℝ)) ≤ 1 := by
  have hAg : A * p * γ * (2 + (g : ℝ)) ^ 2 ≤ 1 / 4 := by
    convert mul_le_mul_of_nonneg_left h hA.le using 1
    · ring
    · field_simp
  have hscale : 1 ≤ (2 + (g : ℝ)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) g]
  constructor
  · exact (le_mul_of_one_le_right (by positivity) hscale).trans hAg
  · have hs : (Real.sqrt (A * p * γ) * (2 + (g : ℝ))) ^ 2 ≤ 1 / 4 := by
      rwa [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith

/-- The correction can be chosen measurably and its oscillations on clipped
windows satisfy the bound of AZ (e.blk.osc). -/
theorem blk_exists_oscillation_moment_of_sqrt_bound (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (κ : ℝ) (hκ : 2 / 3 < κ) (J₀ : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ p : ℝ, 0 < γ → γ ≤ γ₀ → 1 ≤ p → p * Real.sqrt γ ≤ 1 →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (x : Vec d) (m : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
      ∀ ξ : Vec d, vecNorm ξ = 1 →
      let V := cube x m
      ∃ (ℓ : H1Function V) (f : (ℤ → ShellField d) → H10Function V),
        (∀ z, ℓ.toFun z = vecDot ξ z) ∧ (∀ z, ℓ.grad z = ξ) ∧
        StronglyMeasurable (fun ω ↦ (f ω).toH1Function.toScalarL2) ∧
        StronglyMeasurable (fun ω ↦ (f ω).toH1Function.gradToHilbertVectorL2) ∧
        (∀ ω, IsDivFormWeakSolutionOn (coeffField M.nu m ω) V (ℓ + (f ω).toH1Function) 0) ∧
        (∀ q : ℝ, 2 ≤ q → q ≤ 128 * p →
          eLpNorm (fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On V (f ω).toH1Function.toFun)
            (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
        ∀ (y : Vec d), y ∈ V → cube y (m - 1) ⊆ V → ∀ l : ℤ, m - (g : ℤ) ≤ l →
          ∀ q : ℝ, 4 ≤ q → q ≤ 128 * p →
            eLpNorm (fun ω ↦ cubeOscillation (cube y l ∩ V) (min l m) (f ω).toH1Function.toFun)
              (ENNReal.ofReal q) M.P.toMeasure ≤
                ENNReal.ofReal (C * (1 + (g : ℝ)) * Real.sqrt (q * γ)) := by
  obtain ⟨Ce, A, δe, hCe, hA, hδe, henergy⟩ := blk_exists_energy_majorant_of_one_le d cstar hcstar
  obtain ⟨Cχ, δχ, hCχ, hδχ, hchi⟩ := blk_exists_affine_correction_moment d hd cstar hcstar
  obtain ⟨Cl, δl, hCl, hδl, hlocal⟩ := AnomalousScaling.LocalStability.exists_eLpNorm_cubeError_le d hcstar
  obtain ⟨Cp, hCp, hpoint⟩ := blk_exists_oscillation_energy_le d hd
  obtain ⟨_, _, hdiff⟩ := AnomalousScaling.Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨δd, hδd, hdiff⟩ := hdiff cstar hcstar
  let K := max Ce (max Cχ Cl)
  have hK : 0 < K := hCe.trans_le (le_max_left _ _)
  obtain ⟨δ, hδ, hδ256, hrange⟩ :=
    blk_exists_range_smallness_of_sqrt_bound d κ hκ J₀ (1 / (4 * A)) K (by positivity) hK
  let C := Cχ + Cp * (Cχ + 12 * Cl * Ce)
  have hCl0 : 0 < Cl := zero_lt_one.trans_le hCl
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, min δ (min (min δe δχ) (min δl δd)), hC,
    lt_min hδ (lt_min (lt_min hδe hδχ) (lt_min hδl hδd.1)),
    (min_le_left _ _).trans hδ256, ?_⟩
  intro γ p hγ hγle hp hpsγ M hM hrot x m g hg hgh ξ hξ V
  have hγδ := hγle
  simp only [le_min_iff] at hγδ
  obtain ⟨hrβ, hrγ, hrq⟩ := hrange γ p hγ hγδ.1 hpsγ g hgh
  have hgh0 : 0 ≤ (J₀ : ℤ) * blockLength κ γ := (Int.natCast_nonneg g).trans hgh
  have hghR : 0 ≤ (J₀ : ℝ) * (blockLength κ γ : ℝ) := by exact_mod_cast hgh0
  have hqK : 1024 * p ≤ (K * γ)⁻¹ := by
    calc
      _ ≤ 2 ^ 10 * (p + (d : ℝ) * J₀ * (blockLength κ γ : ℝ)) := by
        rw [mul_assoc (d : ℝ)]
        norm_num only [show (2 : ℝ) ^ 10 = 1024 by norm_num]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hghR))
          (show (0 : ℝ) ≤ 1024 by norm_num)
      _ ≤ _ := hrq
  have hqC {D : ℝ} (hD : 0 < D) (hDK : D ≤ K) : 1024 * p ≤ (D * γ)⁻¹ :=
    hqK.trans (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hDK hγ.le))
  obtain ⟨hβsmall, hβg⟩ := blk_oscillation_scale_bounds hA hγ (by linarith) hrβ
  obtain ⟨Θ, _, hΘ, henergy⟩ :=
    henergy γ p M hM hrot hγ hγδ.2.1.1 hp hβsmall (hqC hCe (le_max_left _ _)) x m
  have hrat := (hdiff γ M hM).2 hγδ.2.2.2
  obtain ⟨ℓ, hℓ, hℓg, f, hfval, hfm, hfgm, hf⟩ :=
    blk_exists_measurable_affine_correction M.nu_pos x m ξ
  let χ := fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On V (f ω).toH1Function.toFun
  have hχ (q : ℝ) (hq : 1 ≤ q) (hqp : 2 * q ≤ 1024 * p) :
      eLpNorm χ (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (Cχ * Real.sqrt (q * γ)) := by
    have hχ' := hchi γ M hM hrot hγ hγδ.2.1.2 x m ξ hξ q hq
      (hqp.trans (hqC hCχ ((le_max_left _ _).trans (le_max_right _ _))))
    convert hχ' using 2
    funext ω
    unfold χ
    congr 1
    apply Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.normalizedL2On_congr_ae
    rw [← hfval ω]
    exact (H1Function.coeFn_toScalarL2 (f ω).toH1Function).symm
  refine ⟨ℓ, f, hℓ, hℓg, hfm, hfgm, hf, ?_, ?_⟩
  · intro q hq hqp
    refine (hχ q (by linarith) (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)
  intro y hy hyV l hl q hq hqp
  let I := Finset.Ioc l (m - 1)
  let X := fun t ↦ cubeError M (1 / 64) y t m
  let μ := M.P.toMeasure
  let r := ENNReal.ofReal q
  have hq1 : 1 ≤ q := by linarith
  have hqpos : 0 < q := by linarith
  have hΘq : eLpNorm Θ (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal Ce :=
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))).trans hΘ
  have hX (t : ℤ) (ht : t ∈ I) :
      eLpNorm (X t) (ENNReal.ofReal (2 * q)) μ ≤ ENNReal.ofReal (Cl * Real.sqrt (2 * q * γ)) := by
    have htm := (Finset.mem_Ioc.1 ht).2
    exact hlocal γ M hM hrot hγδ.2.2.1 y t m (by omega) (2 * q) (by linarith)
      ((show 2 * q ≤ 1024 * p by linarith).trans (hqC hCl0
        ((le_max_right _ _).trans (le_max_right _ _))))
  have hcard : (I.card : ℝ) ≤ (g : ℝ) := by
    have : I.card ≤ g := by
      dsimp only [I]
      rw [Int.card_Ioc]
      omega
    exact_mod_cast this
  let S := fun ω ↦ ∑ t ∈ I, X t ω * Θ ω
  let b := Real.sqrt (q * γ)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hsqrt : Real.sqrt (2 * q * γ) ≤ 2 * b := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 (by norm_num)) hb
  have hS : eLpNorm S r μ ≤ ENNReal.ofReal ((g : ℝ) * (2 * Cl * Ce * b)) := by
    refine (blk_oscillation_norm_sum (a := 2 * Cl * Ce * b) hq1 I
      (fun t ω ↦ X t ω * Θ ω) fun t ht ↦ ?_).trans ?_
    · refine (blk_eLpNorm_mul_le hqpos (hX t ht) hΘq (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ (Cl * (2 * b)) * Ce :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hCl0.le) hCe.le
        _ = _ := by ring
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hpoint' : ∀ᵐ ω ∂μ, cubeOscillation (cube y l ∩ V) (min l m) (f ω).toH1Function.toFun ≤
      Cp * (χ ω + 6 * S ω) := by
    filter_upwards [henergy] with ω hω
    let u := ℓ + (f ω).toH1Function
    refine (hpoint M x y m l hy hyV ω ℓ ⟨ξ, Filter.Eventually.of_forall hℓg⟩ (f ω) (hf ω)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hCp.le
    rw [add_le_add_iff_left, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    have ht' := Finset.mem_Ioc.1 ht
    have htm : t ≤ m := by omega
    have hmt : (m : ℝ) - t ≤ (g : ℝ) := by
      have : m - t ≤ (g : ℤ) := by omega
      exact_mod_cast this
    have hσ := (hrat t m htm).2.1
    have hpowγ : (3 : ℝ) ^ (γ * ((m : ℝ) - t)) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (hmt.trans (by linarith)) hγ.le)).trans hrγ
    have hσ4 : (Annealed.sigmaBar M m : ℝ) ≤ 4 * (Annealed.sigmaBar M t : ℝ) := by
      refine hσ.trans (mul_le_mul_of_nonneg_right ?_ (Annealed.sigmaBar M t).2.le)
      linarith
    let β := Real.sqrt (A * p * γ)
    have hpowβ : (3 : ℝ) ^ (β * ((m : ℝ) - t)) ≤ 3 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        ((mul_le_mul_of_nonneg_left (hmt.trans (by linarith)) (Real.sqrt_nonneg _)).trans hβg)
    have hu := hω ξ hξ ℓ hℓ hℓg (f ω) (hf ω) y hy t htm
    rw [Set.inter_eq_left.2 ((chainA_cube_subset y ht'.2).trans hyV)] at hu
    have hΘ0 : 0 ≤ Θ ω := nonneg_of_mul_nonneg_right
      ((show 0 ≤ foEnergy (Annealed.sigmaBar M m) M.nu (cube y t) u.grad by
        unfold foEnergy normalizedL2On; positivity).trans hu) (by positivity)
    have hloc := blk_oscillation_energy_change (Annealed.sigmaBar M t).2 (Annealed.sigmaBar M m).2
      (U := cube y t) (G := u.grad) (ν := M.nu) hσ4
    have henergy' : foEnergy (Annealed.sigmaBar M t) M.nu (cube y t) u.grad ≤ 6 * Θ ω := by
      calc
        _ ≤ 2 * foEnergy (Annealed.sigmaBar M m) M.nu (cube y t) u.grad := hloc
        _ ≤ 2 * ((3 : ℝ) ^ (β * ((m : ℝ) - t)) * Θ ω) := by gcongr
        _ ≤ 2 * (3 * Θ ω) := by gcongr
        _ = _ := by ring
    have hX0 : 0 ≤ X t ω := by
      unfold X cubeError
      apply homogErrorS_nonneg
      norm_num
    calc
      _ ≤ X t ω * (6 * Θ ω) := mul_le_mul_of_nonneg_left henergy' hX0
      _ = _ := by ring
  have hχq := hχ q hq1 (by linarith)
  have h6S : eLpNorm ((6 : ℝ) • S) r μ ≤
      ENNReal.ofReal (6 * ((g : ℝ) * (2 * Cl * Ce * b))) := by
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
    gcongr
  have hnon : ∀ ω, 0 ≤ cubeOscillation (cube y l ∩ V) (min l m) (f ω).toH1Function.toFun := by
    intro ω
    unfold cubeOscillation normalizedL2On
    positivity
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ cubeOscillation (cube y l ∩ V) (min l m) (f ω).toH1Function.toFun) μ := by
    have h := (blk_stronglyMeasurable_clipped_oscillation x m l hfm).comp_measurable
      (measurable_const.prodMk measurable_id (f := fun _ : ℤ → ShellField d ↦ (⟨y, hy⟩ : V)))
    have he (ω : ℤ → ShellField d) := congrFun (congrFun
      (chain_osc_congr (z := x) (mΞ := m) (f ω).toH1Function.coeFn_toScalarL2) l) y
    convert h.aestronglyMeasurable using 1
    funext ω
    exact (he ω).symm
  refine (eLpNorm_mono_ae (g := Cp • (χ + (6 : ℝ) • S)) hmeas ?_).trans ?_
  · filter_upwards [hpoint'] with ω hω
    rw [Real.norm_of_nonneg (hnon ω)]
    exact hω.trans (le_abs_self _)
  change eLpNorm (Cp • (χ + (6 : ℝ) • S)) r μ ≤ _
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg hCp.le]
  refine (mul_le_mul' le_rfl ((eLpNorm_add_le (ENNReal.one_le_ofReal.2 hq1)).trans
    (add_le_add hχq h6S))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hCp.le]
  apply ENNReal.ofReal_le_ofReal
  dsimp only [C]
  nlinarith only [mul_nonneg (mul_nonneg hCχ.le (by positivity : 0 ≤ (g : ℝ))) hb,
    mul_nonneg (mul_nonneg (mul_nonneg hCl0.le hCe.le) hCp.le) hb,
    mul_nonneg (mul_nonneg hCχ.le hCp.le) (mul_nonneg (Nat.cast_nonneg (α := ℝ) g) hb),
    mul_nonneg hCχ.le (mul_nonneg (by positivity : 0 ≤ 1 + (g : ℝ)) hb)]

theorem blk_exists_oscillation_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) (κ : ℝ) (hκ : 2 / 3 < κ) (J₀ : ℕ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ c : ℝ, 0 < c → c ≤ 1 → ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (x : Vec d) (m : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
      ∀ ξ : Vec d, vecNorm ξ = 1 →
      let V := cube x m
      ∃ (ℓ : H1Function V) (f : (ℤ → ShellField d) → H10Function V),
        (∀ z, ℓ.toFun z = vecDot ξ z) ∧ (∀ z, ℓ.grad z = ξ) ∧
        StronglyMeasurable (fun ω ↦ (f ω).toH1Function.toScalarL2) ∧
        StronglyMeasurable (fun ω ↦ (f ω).toH1Function.gradToHilbertVectorL2) ∧
        (∀ ω, IsDivFormWeakSolutionOn (coeffField M.nu m ω) V (ℓ + (f ω).toH1Function) 0) ∧
        (∀ q : ℝ, 2 ≤ q → q ≤ 128 * p →
          eLpNorm (fun ω ↦ (3 : ℝ) ^ (-m) * normalizedL2On V (f ω).toH1Function.toFun)
            (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ))) ∧
        ∀ (y : Vec d), y ∈ V → cube y (m - 1) ⊆ V → ∀ l : ℤ, m - (g : ℤ) ≤ l →
          ∀ q : ℝ, 4 ≤ q → q ≤ 128 * p →
            eLpNorm (fun ω ↦ cubeOscillation (cube y l ∩ V) (min l m) (f ω).toH1Function.toFun)
              (ENNReal.ofReal q) M.P.toMeasure ≤
                ENNReal.ofReal (C * (1 + (g : ℝ)) * Real.sqrt (q * γ)) := by
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀max, h⟩ := blk_exists_oscillation_moment_of_sqrt_bound d hd cstar hcstar κ hκ J₀
  refine ⟨C, γ₀, hC, hγ₀, hγ₀max, fun c hc hc1 γ p hr ↦ ?_⟩
  obtain ⟨_, _, _, _, hpsγ, _⟩ := Proof.recurrence_blockLength_range hκ hc hc1 hγ₀max hr
  exact h γ p hr.1 hr.2.1 (one_le_two.trans hr.2.2.1) hpsγ

end AnomalousScaling.Block
