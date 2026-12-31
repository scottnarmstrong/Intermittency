module

public import MatrixChaos.Brownian.Sde.Basic
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.tensorH
public import MatrixChaos.Common.Euler.Defs.Product
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Ito.Exist.Conv
import MatrixChaos.Common.Ito.Exist.Ito
import MatrixChaos.Common.Ito.Unique.Two
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Frozen.det_leftBrownian
import MatrixChaos.Frozen.leftBrownian_spec

/-! # The Itô equation for `𝐇`: existence, adaptedness and uniqueness

Instantiation of the Itô layer (`Common/Ito/Exist`, `Common/Ito/Unique`) with the driver `β G`,
the augmented filtration of `G` and the independence of the future
(`sections/06-pf-brownian.tex:12`, `01-statements.tex:95`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- A continuous version of `𝐇` is adapted to the augmented filtration of the driver. -/
theorem stronglyMeasurable_leftBrownian_version (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β))
    (t : ℝ≥0) : StronglyMeasurable[augmentedFiltration P G hG.measurable t] (Y t) :=
  stronglyMeasurable_augmentedFiltration_of_ae_eq hG.measurable (hY.1 t)
    (measurable_leftBrownian_augmentedFiltration hG β t) (hY.2.2 t)

/-- The dyadic Euler products converge in `L²` to every version of `𝐇`. -/
theorem tendstoInL2_leftBrownian_version (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β))
    (s : ℝ≥0) : TendstoInL2 P (fun n : ℕ => eulerProd (fun t ω => β • G t ω)
      (uniformPartition s (2 ^ n))) atTop (Y s) := by
  have h := (leftBrownian_spec hG β s).1
  simp only [eulerProduct_eq_eulerProd] at h
  exact tendstoInL2_congr_limit h (hY.2.2 s).symm

/-- **Existence for `d𝐇 = dβG 𝐇`**: the Itô sums of any continuous version converge in probability
to `Y_t - 1`. -/
theorem tendstoInMeasure_stochSum_leftBrownian (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β))
    (t : ℝ≥0) (i j : Fin d) :
    TendstoInMeasure P
      (fun n ω => stochSum 0 (fun t ω => β • G t ω) (fun _ _ => 1) Y 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Y t ω - 1) i j) :=
  tendstoInMeasure_stochSum_zero_left (hG.isEulerDriver β t)
    (fun s _ => tendstoInL2_leftBrownian_version hG β hY s) le_rfl i j

omit [IsProbabilityMeasure P] in
/-- The driver `β G` is adapted to the augmented filtration of `G`. -/
theorem measurable_driver_augmentedFiltration (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (t : ℝ≥0) :
    Measurable[augmentedFiltration P G hG.measurable t] (fun ω => β • G t ω) :=
  have h : MeasurableSpace.comap (G t) inferInstance ≤ augmentedFiltration P G hG.measurable t :=
    le_sup_of_le_left (le_iSup₂_of_le t le_rfl le_rfl)
  (Measurable.of_comap_le h).const_smul β

omit [IsProbabilityMeasure P] in
/-- **Uniqueness for `d𝐇 = dβG 𝐇`**: two continuous adapted solutions are indistinguishable. -/
theorem ae_eq_of_stochSum_left (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {Y Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hYc : ∀ ω, Continuous fun t => Y t ω) (hZc : ∀ ω, Continuous fun t => Z t ω)
    (hYa : ∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (Y t))
    (hZa : ∀ t, StronglyMeasurable[augmentedFiltration P G hG.measurable t] (Z t))
    (hY : ∀ t i j, TendstoInMeasure P
      (fun n ω => stochSum 0 (fun t ω => β • G t ω) (fun _ _ => 1) Y 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Y t ω - 1) i j))
    (hZ : ∀ t i j, TendstoInMeasure P
      (fun n ω => stochSum 0 (fun t ω => β • G t ω) (fun _ _ => 1) Z 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Z t ω - 1) i j)) :
    ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω := by
  have h := fun N : ℕ => itoUnique_ae_eq (𝓕 := augmentedFiltration P G hG.measurable) (Λ := N)
    (hG.isEulerDriver β N) (fun t _ => measurable_driver_augmentedFiltration hG β t)
    (fun s t hst _ => indep_increment_augmentedFiltration hG β hst) 1
    (fun t _ => measurable_of_stronglyMeasurable_matrix (hYa t))
    (fun t _ => measurable_of_stronglyMeasurable_matrix (hZa t))
    (fun ω => (hYc ω).continuousOn) (fun ω => (hZc ω).continuousOn)
    (fun t _ => hY t) (fun t _ => hZ t)
  filter_upwards [ae_all_iff.2 h] with ω hω t
  obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
  exact hω N t (by exact_mod_cast hN)

/-- The determinant of the normalised `𝐇°_t = e^{β² h(𝖢) t/2} 𝐇_t` is one. -/
theorem ae_det_exp_smul_leftBrownian (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (Real.exp (β ^ 2 * tensorH σS2 σΩ2 * t / 2) • Y t ω).det = 1 := by
  filter_upwards [det_leftBrownian hd hS hΩ hne hG β hY] with ω hω t
  rw [det_smul, hω t, Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_add]
  rw [show (d : ℝ) * (β ^ 2 * tensorH σS2 σΩ2 * t / 2) + -(d * β ^ 2 * tensorH σS2 σΩ2 * t) / 2 = 0
    by ring, Real.exp_zero]

end MatrixChaos
