module

public import AnomalousScaling.FirstOrder.PropAB.Chain
import AnomalousScaling.FirstOrder.Defs.Cells
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# The sum over cubes

AZ `(e.fo.sum)` (`sections/13-first-order.tex:332-338`): the slope on `W' = z' + □_{t₀}` of
`δu - ψ`, with `δu, ψ ∈ H¹₀(V)`, `V = x_V + □_m`, is bounded by the sum over `U = V` and
`U = z' + □_t`, `t₀ < t ≤ m - 2`, of
`ε(U) 𝖾(U;δu) + ε(U)(1+ε(U)) 𝖿(U;g) + 𝗊(U;b)`. This is `l.fo.propagation`(a) on the chain
below `z' + □_{m-2}` and on the whole cube `V`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- `M(V;φ) ≤ 3^{-m} ‖φ‖_{L̲²(V)}` on `V = x_V + □_m`. -/
private theorem os3_oscillation_le_norm (x : Vec d) (l : ℤ) {F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict (cube x l))) :
    cubeOscillation (cube x l) l F ≤ (3 : ℝ) ^ (-l) * normalizedL2On (cube x l) F := by
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg zero_le_three _)
  have : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x l).ne
  have hV : (volume (cube x l)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (volume_cube_pos x l).ne' (volume_cube_lt_top x l).ne).ne'
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (foVariance_le hV hF)
    (inv_nonneg.2 ENNReal.toReal_nonneg))

/-- **AZ `(e.fo.sum)`.** -/
theorem fo_oneShell_sum (d : ℕ) [NeZero d] (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s)
    (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (xV : Vec d) (m : ℤ) (z' : Vec d) (t₀ : ℤ), t₀ ≤ m - 2 →
      cube z' (m - 2) ⊆ cube xV m →
      ∀ η : CoeffField d, IsUniformlyElliptic (cube xV m) η →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (cube xV m), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ (v ψ : H10Function (cube xV m)) (g b : Vec d → Vec d),
      MemVectorL2 (cube xV m) g → fracSeminorm s (cube xV m) g ≠ ∞ →
      MemVectorL2 (cube xV m) b →
      IsDivFormWeakSolutionOn η (cube xV m) v.toH1Function g →
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube xV m) ψ.toH1Function (g - b) →
      ∀ hF : MemLp (fun y ↦ v.toH1Function.toFun y - ψ.toH1Function.toFun y) 2
          (volume.restrict (cube z' t₀)),
        vecNorm (affineSlope (cube z' t₀) (AnomalousScaling.TwoLevel.isBox_cube z' t₀).affineDomain
            (hF.toLp _)) ≤
          C * ((foError (s / 8) σ xV m η * foEnergy σ ν (cube xV m) v.toH1Function.grad +
              foError (s / 8) σ xV m η * (1 + foError (s / 8) σ xV m η) *
                foForcing σ s xV m g + foNegForcing σ xV m b) +
            ∑ t ∈ Finset.Ioc t₀ (m - 2),
              (foError (s / 8) σ z' t η * foEnergy σ ν (cube z' t) v.toH1Function.grad +
                foError (s / 8) σ z' t η * (1 + foError (s / 8) σ z' t η) *
                  foForcing σ s z' t g + foNegForcing σ z' t b)) := by
  obtain ⟨CA, hCA, HA⟩ := fo_propagation_chain d hd hs hs8
  obtain ⟨CD, hCD, HD⟩ := fo_propagation_dirichlet d hd hs hs8
  set K : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * (2 : ℕ)) with hK
  have hK0 : 0 < K := Real.rpow_pos_of_pos three_pos _
  refine ⟨CA * (K * CD) + CA, add_pos (mul_pos hCA (mul_pos hK0 hCD)) hCA, ?_⟩
  intro xV m z' t₀ ht₀ hsub η hη ν hν hsymm σ hσ v ψ g b hg hgf hb hv hψ hF
  have hτ0 : 0 < s / 8 := div_pos hs (by norm_num)
  set Y : Vec d → ℤ → ℝ := fun x t ↦
    foError (s / 8) σ x t η * foEnergy σ ν (cube x t) v.toH1Function.grad +
      foError (s / 8) σ x t η * (1 + foError (s / 8) σ x t η) * foForcing σ s x t g +
      foNegForcing σ x t b with hY
  have hY0 : ∀ x t, 0 ≤ Y x t := fun x t ↦ by
    have hε : 0 ≤ foError (s / 8) σ x t η := foError_nonneg hτ0 ..
    exact add_nonneg (add_nonneg (mul_nonneg hε (foEnergy_nonneg ..))
      (mul_nonneg (mul_nonneg hε (by linarith only [hε])) (foForcing_nonneg hσ.le ..)))
      (foNegForcing_nonneg hσ.le ..)
  change _ ≤ (CA * (K * CD) + CA) * (Y xV m + ∑ t ∈ Finset.Ioc t₀ (m - 2), Y z' t)
  have hsubt : ∀ t, t ≤ m - 2 → cube z' t ⊆ cube xV m := fun t ht ↦
    (compare_cube_mono z' ht).trans hsub
  have hopen : ∀ x t, IsOpen (cube (d := d) x t) := fun x t ↦ (compare_cube_domain x t).1.isOpen
  set v₁ := v.toH1Function.restrict (hopen z' (m - 2)) hsub with hv₁
  set ψ₁ := ψ.toH1Function.restrict (hopen z' (m - 2)) hsub with hψ₁
  have hchain := HA z' t₀ (m - 2) ht₀ η (compare_isUniformlyElliptic_mono hη hsub) ν hν
    (ae_restrict_of_ae_restrict_of_subset hsub hsymm) σ hσ v₁ ψ₁ (fun _ ↦ g) (fun _ ↦ b)
    (fun t ht ↦ by
      have h := hsubt t (Finset.mem_Ioc.1 ht).2
      refine ⟨hg.mono_measure (Measure.restrict_mono h le_rfl), ?_,
        hb.mono_measure (Measure.restrict_mono h le_rfl)⟩
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
        (by norm_num) (ENNReal.div_ne_top (volume_cube_lt_top xV m).ne
          (volume_cube_pos _ _).ne')) hgf)
        (foFracSeminorm_subset_le h (volume_cube_pos xV m).ne' (volume_cube_lt_top xV m).ne
          s g))
    (fun t _ ht ↦ ⟨isDivFormWeakSolutionOn_restrict _ _
        (isDivFormWeakSolutionOn_restrict _ _ hv),
      isDivFormWeakSolutionOn_restrict _ _ (isDivFormWeakSolutionOn_restrict _ _ hψ)⟩)
    (s / 8) (Or.inl rfl) hF
  have hFV : MemLp (fun y ↦ v.toH1Function.toFun y - ψ.toH1Function.toFun y) 2
      (volume.restrict (cube xV m)) := v.toH1Function.memL2.sub ψ.toH1Function.memL2
  have hdir : (3 : ℝ) ^ (-m) * normalizedL2On (cube xV m)
        (fun y ↦ v.toH1Function.toFun y - ψ.toH1Function.toFun y) ≤ CD * Y xV m :=
    HD xV m η hη ν hν hsymm σ hσ g b hg hgf hb v.toH1Function ψ.toH1Function hv hψ
      ⟨v - ψ, Filter.Eventually.of_forall fun y ↦ by
        change v.toH1Function.toFun y + (-1 : ℝ) * ψ.toH1Function.toFun y = _
        ring⟩ (s / 8) (Or.inl rfl)
  have htop : cubeOscillation (cube z' (m - 2)) (m - 2)
        (fun y ↦ v.toH1Function.toFun y - ψ.toH1Function.toFun y) ≤ K * (CD * Y xV m) :=
    (foGood_oscillation_le hsub (n := 2) (by push_cast; omega) hFV).trans
      (mul_le_mul_of_nonneg_left ((os3_oscillation_le_norm xV m hFV).trans hdir) hK0.le)
  have hS : 0 ≤ ∑ t ∈ Finset.Ioc t₀ (m - 2), Y z' t := Finset.sum_nonneg fun t _ ↦ hY0 _ _
  have hM0 : 0 ≤ cubeOscillation (cube z' t₀) t₀
      (fun y ↦ v.toH1Function.toFun y - ψ.toH1Function.toFun y) :=
    mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  refine ((le_add_of_nonneg_left hM0).trans hchain).trans ?_
  change CA * (cubeOscillation (cube z' (m - 2)) (m - 2)
      (fun y ↦ v.toH1Function.toFun y - ψ.toH1Function.toFun y) +
    ∑ t ∈ Finset.Ioc t₀ (m - 2), Y z' t) ≤ _
  refine (mul_le_mul_of_nonneg_left (add_le_add htop le_rfl) hCA.le).trans ?_
  have h1 := mul_nonneg (mul_nonneg hCA.le (mul_nonneg hK0.le hCD.le)) hS
  have h2 := mul_nonneg hCA.le (hY0 xV m)
  linarith only [h1, h2]

end AnomalousScaling.FirstOrder
