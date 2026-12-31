module

public import AnomalousScaling.Weighted.Leaf.Drift
public import AnomalousScaling.Weighted.Leaf.Fields
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Weighted.Defs.Continuity
public import AnomalousScaling.Weighted.Defs.Maximal
import AnomalousScaling.Prelim.RegAB.Localized
import AnomalousScaling.Prelim.RegAB.Size
import AnomalousScaling.Prelim.RegC.Representative
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section5.Support.VecGauge

/-!
# Localized drift on a leaf

The localized count and the representative on the closed child cube
give the drift estimate in AZ 08:674–678.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Decay
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Prelim
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Support

private theorem leaf_sizeDelta_congr_ae {d : ℕ} (σ : ℤ → ℝ) (l : ℤ) {W : Set (Vec d)}
    {u v : Vec d → Vec d} (h : u =ᵐ[volume.restrict W] v) :
    sizeDelta σ l W u = sizeDelta σ l W v := by
  unfold sizeDelta holderHalfSeminorm
  congr 1
  refine iInf_congr fun f ↦ ?_
  rw [show (f =ᵐ[volume.restrict W] u) = (f =ᵐ[volume.restrict W] v) from
    propext ⟨fun ha ↦ ha.trans h, fun ha ↦ ha.trans h.symm⟩]

/-- At the child scale the count factor controls the forcing induced by a
skew perturbation. The parent solution can be any normalized weak solution. -/
theorem exists_leaf_localized_drift (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4), ∃ (ε₀ δcnt t₀ H₀ CX Cdr : ℝ),
      ε₀ ∈ Set.Ioc 0 (1 / 4) ∧ δcnt ∈ Set.Ioc 0 1 ∧ t₀ ∈ Set.Ioc 0 1 ∧
      8 ≤ H₀ ∧ 1 ≤ CX ∧ 1 ≤ Cdr ∧
      ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ {h : ℕ}, H₀ ≤ (h : ℝ) → ∀ {T : Finset ℤ}, IsMarkedScales h T →
      ∀ (w : Window d) (j : Fin d → ℤ) (_hj : j ∈ cellIndex d 0 h) (ω : ℤ → ShellField d),
      let v := childWindow h w j
      let B := rotCube v.rot v.centre (v.scale + 1)
      let σ := sigmaBar M
      ∀ {Cδ : ℝ}, 1 ≤ Cδ →
      ∀ {r Z : ℝ}, 0 ≤ r → 0 ≤ Z →
      ∀ {K q : Vec d → Mat d}, K ∈ w.perturbations γ r → q ∈ v.perturbations γ Z →
      (σ w.scale)⁻¹ * (3 : ℝ) ^ (γ * (w.scale : ℝ)) * r ≤ t₀ →
      windowCount M.nu σ δcnt ε₀ h T v w.scale ω ≠ ⊤ →
      ∀ (u : H1Function w.carrier),
      IsAdmissiblePair w (fun x ↦ coeffField M.nu w.scale ω x + K x) u (fun _ ↦ 0) →
      let g := fun x ↦ (u.toFun x - volumeAverage v.carrier u.toFun) • skewFieldDiv q x
      ENNReal.ofReal Cδ * sizeDelta σ v.scale v.carrier g ≤
        ENNReal.ofReal (Cdr * Cδ * Real.sqrt γ * Z * cubeOscillation B (v.scale + 1) u.toFun) *
          rootCountExp M.nu σ CX δcnt ε₀ h T v w.scale ω := by
  obtain ⟨γ₁, hγ₁, ε₀, δcnt, t₀, H₀, CX, C, hε, hδ, ht₀, hH, hCX, hC, hreg⟩ :=
    exists_regularity_localized d hd hcstar
  obtain ⟨γ₂, hγ₂, Cd, hCd, hforce⟩ := exists_leaf_sizeDelta_skew d hcstar
  let Cdr := Cd * C * Real.exp CX
  have hCdr : 1 ≤ Cdr := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hCd hC) (Real.one_le_exp (by linarith only [hCX]))
  refine ⟨min γ₁ γ₂, ⟨lt_min hγ₁.1 hγ₂.1, (min_le_left ..).trans hγ₁.2⟩,
    ε₀, δcnt, t₀, H₀, CX, Cdr, hε, hδ, ht₀, hH, hCX, hCdr, ?_⟩
  intro γ M hM hγ h hh T hT w j hj ω v B σ Cδ hCδ r Z hr hZ K q hK hq hKsize hfinite u hu g
  have hh' : 2 ≤ (h : ℤ) := by
    have H : (8 : ℝ) ≤ h := hH.trans hh
    exact_mod_cast (show 2 ≤ h by exact_mod_cast (show (2 : ℝ) ≤ h by linarith only [H]))
  have hB := rotCube_isDomain v.rot.2 v.centre (v.scale + 1)
  have hBw : B ⊆ w.carrier := rotCube_child_subset hj (.inl (by
    change w.scale - (h : ℤ) + 1 ≤ w.scale - 1
    omega))
  have hσ (i : ℤ) : 0 < σ i := (Annealed.sigmaBar M i).2
  obtain ⟨hBK, hsize⟩ := leaf_skewSize_of_perturbation hr (hσ w.scale) hK (i := w.scale) le_rfl
    (hBw.trans (subset_closure.trans (leaf_closure_carrier_subset w)))
  have hsize' := hsize.trans (ENNReal.ofReal_le_ofReal hKsize)
  let uB := u.restrict hB.1 hBw
  have huB := isDivFormWeakSolutionOn_restrict hB.1 hBw hu.2
  let U := matVecMul (v.rot : Mat d) ⁻¹' v.nbhd (rhoC d)
  have hU : {x : Vec d | ‖x - v.centre‖ < 2 / 3 * (3 : ℝ) ^ v.scale} ⊆ U := by
    intro x hx
    refine ⟨matVecMul (v.rot : Mat d) v.centre, v.centre_mem_carrier, ?_⟩
    rw [← show matVecMul (v.rot : Mat d) (x - v.centre) =
      matVecMul (v.rot : Mat d) x - matVecMul (v.rot : Mat d) v.centre from Matrix.mulVec_sub _ _ _,
      vecNorm_matVecMul_orthogonal v.rot.2]
    have hc : (2 / 3 : ℝ) ≤ rhoC d := by
      unfold rhoC rho2
      have H : (0 : ℝ) ≤ 3 ^ cG d := by positivity
      linarith only [H]
    have hdpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by positivity)
    exact (vecNorm_le_sqrt_dim_mul_norm _).trans_lt
      ((mul_lt_mul_of_pos_left hx hdpos).trans_le (by
        rw [← mul_assoc, mul_comm (Real.sqrt d)]
        gcongr))
  have hgap (s : ℤ) (hs : s ∈ T) (t : ℤ) (ht : t ∈ T) (hst : s < t) :
      (h : ℝ) ≤ (t : ℝ) - s := by
    have H := hT s hs t ht hst.ne
    rw [abs_of_neg (sub_neg.2 hst), neg_sub] at H
    exact_mod_cast H
  have heq : regularityThreshold T v.scale h ε₀ = countThreshold ε₀ h T v.scale := by
    funext l
    unfold regularityThreshold countThreshold
    have hfilter :
        T.filter (fun t : ℤ ↦ (l : ℝ) + (h : ℝ) ≤ t ∧ t ≤ v.scale) =
          T.filter (fun t : ℤ ↦ l + (h : ℤ) ≤ t ∧ t ≤ v.scale) := by
      refine Finset.filter_congr fun t _ ↦ and_congr_left' ?_
      constructor <;> intro H <;> exact_mod_cast H
    rw [hfilter]
    simp only [Int.cast_sub, neg_div]
  have hzero : sizeDelta σ (v.scale + 1) B (fun _ ↦ 0) = 0 := by
    change sizeDelta σ (v.scale + 1) B (0 : Vec d → Vec d) = 0
    simpa only [zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul] using
      (sizeDelta_smul σ (v.scale + 1) B 0 (0 : Vec d → Vec d))
  let X := windowCount M.nu σ δcnt ε₀ h T v w.scale ω
  let A := Real.exp (CX * (X.toReal + 1)) * cubeOscillation B (v.scale + 1) u.toFun
  have hN0 : 0 ≤ cubeOscillation B (v.scale + 1) u.toFun := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hA0 : 0 ≤ A := mul_nonneg (Real.exp_nonneg _) hN0
  have hMloc :
      (if X = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (CX * (X.toReal + 1)))) *
        normalizedSize σ Cδ (v.scale + 1) B uB.toFun (fun _ ↦ 0) = ENNReal.ofReal A := by
    rw [ite_eq_right hfinite, normalizedSize, hzero, mul_zero, add_zero,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rfl
  have hX : badScaleCount M.nu σ T v.rot ω v.scale w.scale U δcnt
      (regularityThreshold T v.scale h ε₀) = X := by
    rw [heq]
    rfl
  have hloc := (hreg γ M hM (hγ.trans (min_le_left ..)) h hh T hgap
    (show v.scale ≤ w.scale by change w.scale - (h : ℤ) ≤ _; omega)
    v.rot v.rot.2 v.centre U hU ω K hBK (.inr hsize') (fun _ ↦ 0) MemLp.zero' uB huB Cδ hCδ).2
  have hσeq : (fun k ↦ (Annealed.sigmaBar M k : ℝ)) = σ := rfl
  rw [hσeq, hX] at hloc
  have hloc' : (if X = ⊤ then ⊤ else ENNReal.ofReal (Real.exp (CX * (X.toReal + 1)))) *
      normalizedSize σ Cδ (v.scale + 1) B uB.toFun (fun _ ↦ 0) ≠ ⊤ → _ := hloc
  rw [hMloc] at hloc'
  obtain ⟨u', hcont, hae, hholder, hbounded⟩ := hloc' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hA0] at hholder hbounded
  obtain ⟨hcont', hae', hhold', hB'⟩ :=
    regularity_representative_on_topCube v.rot.2 v.centre v.scale u.toFun u' (C * A)
      hcont hae hholder hbounded
  obtain ⟨hqr, hqsize⟩ := leaf_skewSize_of_perturbation hZ one_pos hq le_rfl
    (subset_closure.trans (leaf_closure_carrier_subset v))
  simp only [inv_one, one_mul] at hqsize
  have hF := hforce M hM (hγ.trans (min_le_right ..)) v.rot v.rot.2 v.centre v.scale
    u' hcont' q hqr (mul_nonneg (by positivity) hA0) hZ hhold' hB' hqsize
  change u' =ᵐ[volume.restrict v.carrier] u.toFun at hae'
  have havg : volumeAverage v.carrier u' = volumeAverage v.carrier u.toFun := by
    rw [volumeAverage, volumeAverage, integral_congr_ae hae']
  have hge : (fun x ↦ (u' x - volumeAverage v.carrier u') • skewFieldDiv q x)
      =ᵐ[volume.restrict v.carrier] g := by
    filter_upwards [hae'] with x hx
    rw [havg, hx]
  rw [← leaf_sizeDelta_congr_ae σ v.scale hge]
  refine (mul_le_mul_right hF _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (zero_le_one.trans hCδ), rootCountExp, countExponential,
    ite_eq_right hfinite, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [A, Cdr]
  rw [mul_add, mul_one, Real.exp_add]
  ring

end AnomalousScaling.Weighted
