module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.augmentedFiltration
import MatrixChaos.Brownian.Indep.Restart
import MatrixChaos.Brownian.Api.Separable
import MatrixChaos.Common.Euler.MomentsQ.SmallTime
import MatrixChaos.Common.Euler.L2.Energy
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Brownian.Moments.Dyadic
import MatrixChaos.Separable.Restart.Chaos
import MatrixChaos.Common.Law.NullSets

/-! The local square error of an Euler update with the exact chaos at its left endpoint. -/

public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X Y E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}

omit [IsProbabilityMeasure P] in
/-- Fixed-point values of a measurable driving-noise version are adapted to the
null-augmented filtration of the original field. -/
theorem measurable_noise_version_past
    (hm : ∀ t x, Measurable fun ω => Y t ω x)
    (he : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x)
    {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable[augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u)) t]
      (fun ω => Y s ω x) := by
  let ℱ := augmentedFiltration P X (fun u => Measurable.of_eval (hX.measurable u))
  have hXs : Measurable[ℱ t] (X s) :=
    Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le s hst le_rfl))
  have h := measurable_sup_nullSets_of_ae_eq (ℱ.le t) (hm s x)
    ((measurable_pi_apply x).comp hXs) (he s x)
  exact h.mono (sup_eq_left.mpr (le_sup_right : _ ≤ ℱ t)).le le_rfl

private theorem noise_remainder_indep
    {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (s u : ℝ≥0) :
    IndepFun (fun ω => leftBrownian (hG.shift s) β u ω - 1 - β • (G (s + u) ω - G s ω))
      (leftBrownian hG β s) P := by
  have : PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le (Indep.sup_nullSets (hG.indep_shift s).symm).symm ?_ ?_
  · have hU := measurable_leftBrownian_augmentedFiltration (hG.shift s) β u
    have hB : Measurable[⨆ r, MeasurableSpace.comap (fun ω => G (s + r) ω - G s ω)
      inferInstance] (fun ω => G (s + u) ω - G s ω) :=
      Measurable.of_comap_le (le_iSup (fun r : ℝ≥0 => MeasurableSpace.comap
        (fun ω => G (s + r) ω - G s ω) inferInstance) u)
    have hU' := hU.mono (sup_le_sup_right (iSup₂_le fun r _ =>
      le_iSup (fun a : ℝ≥0 => MeasurableSpace.comap
        (fun ω => G (s + a) ω - G s ω) inferInstance) r) _) le_rfl
    exact ((hU'.sub measurable_const).sub ((hB.mono le_sup_left le_rfl).const_smul β)).comap_le
  · exact (measurable_leftBrownian_augmentedFiltration hG β s).comap_le

private theorem noise_past_energy_le
    {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (hd : 2 ≤ d)
    (hK : 0 ≤ β ^ 2 * tensorC σS2 σΩ2) {s T : ℝ≥0} (hs : s ≤ T) :
    EulerL2.energy P (leftBrownian hG β s) ≤ d * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * T) := by
  have H := hG.integral_frobNorm_rpow_dyadicLimit_le hd β s le_rfl (leftBrownian_spec hG β s).1
  refine (show EulerL2.energy P (leftBrownian hG β s) ≤ d * Real.exp (β ^ 2 * tensorC σS2 σΩ2 * s) by
    simpa only [EulerL2.energy, Real.rpow_two, show (2 : ℝ) / 2 = 1 by norm_num,
      show (2 : ℝ) * (2 - 1) / 2 = 1 by norm_num, Real.rpow_one, one_mul] using H.2).trans ?_
  gcongr

private theorem noise_remainder_eq (hE : IsJointVersion hX β E)
    (hY : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x)
    (hk0 : k₀ 0 = 1) (s u : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    let hG := hX.isSlBrownian_apply hk0 x
    (fun ω => E (s + u) ω x - E s ω x -
      (β • (Y (s + u) ω x - Y s ω x)) * E s ω x) =ᵐ[P]
    fun ω => (leftBrownian (hG.shift s) β u ω - 1 - β • (X (s + u) ω x - X s ω x)) *
      leftBrownian hG β s ω := by
  let G (t : ℝ≥0) (ω : Ω) := X t ω x
  let hG : IsSlBrownian P G σS2 σΩ2 := hX.isSlBrownian_apply hk0 x
  let Z := leftBrownian hG β s
  change _ =ᵐ[P] fun ω => (_ - 1 - β • (G (s + u) ω - G s ω)) * Z ω
  have hz : sepChaos hX β s x = Z :=
    ((sepChaos_spec hX β s x).2 _ (leftBrownian_spec hG β s).1).symm
  have hz' : sepChaos hX β (s + u) x = leftBrownian hG β (s + u) :=
    ((sepChaos_spec hX β (s + u) x).2 _ (leftBrownian_spec hG β (s + u)).1).symm
  filter_upwards [hE.2 s x, hE.2 (s + u) x, hY s x, hY (s + u) x,
      (leftBrownian_restart hG β u s).1] with ω hs ht hys hyt hr
  change E (s + u) ω x = _ at ht
  change E s ω x = _ at hs
  rw [ht, hs, hys, hyt, hz, hz', hr, sub_mul, sub_mul, one_mul]

/-- At each spatial point, the local Euler remainder has second moment of order
the squared interval length, uniformly for time in a fixed bounded interval. -/
theorem exists_integral_sq_noiseEuler_remainder_le (hd : 2 ≤ d)
    (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hk0 : k₀ 0 = 1)
    (hE : IsJointVersion hX β E)
    (hY : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s u : ℝ≥0}, s + u ≤ T →
      ∀ x : EuclideanSpace ℝ (Fin d),
      let R (ω : Ω) := E (s + u) ω x - E s ω x -
        (β • (Y (s + u) ω x - Y s ω x)) * E s ω x
      (∀ i j, MemLp (fun ω => R ω i j) 2 P) ∧
        (∫ ω, frobNorm (R ω) ^ 2 ∂P) ≤ C * (u : ℝ) ^ 2 := by
  let c := β ^ 2 * ⨆ i : Fin d, ⨆ j : Fin d, ⨆ k : Fin d, ⨆ l : Fin d,
    |isoTensor d σS2 σΩ2 i j k l|
  obtain ⟨B, hB, hstep⟩ :=
    IsEulerDriver.integral_frobNorm_sq_limit_sub_one_sub_le (Ω := Ω) (d := d) c T
  let K := β ^ 2 * tensorC σS2 σΩ2
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (add_nonneg hS hΩ)
  refine ⟨B * (d * Real.exp (K * T)), by positivity, ?_⟩
  intro s u hsu x
  let G (t : ℝ≥0) (ω : Ω) := X t ω x
  let hG : IsSlBrownian P G σS2 σΩ2 := hX.isSlBrownian_apply hk0 x
  let Z := leftBrownian hG β s
  let U := leftBrownian (hG.shift s) β u
  let V (ω : Ω) := U ω - 1 - β • (G (s + u) ω - G s ω)
  let R (ω : Ω) := E (s + u) ω x - E s ω x -
    (β • (Y (s + u) ω x - Y s ω x)) * E s ω x
  have he : R =ᵐ[P] fun ω => V ω * Z ω := noise_remainder_eq hE hY hk0 s u x
  have hind : IndepFun V Z P := noise_remainder_indep hG β s u
  have hZ (i j : Fin d) : MemLp (fun ω => Z ω i j) 2 P := (leftBrownian_spec hG β s).1.1 i j
  have hV (i j : Fin d) : MemLp (fun ω => V ω i j) 2 P := by
    have hu := (leftBrownian_spec (hG.shift s) β u).1.1 i j
    have hi := (((hG.shift s).cov u).1 i j).1.const_mul β
    exact (hu.sub (memLp_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j))).sub hi
  have hVu : TendstoInL2 P (fun n : ℕ => eulerProd
      (fun r ω => β • (G (s + r) ω - G s ω)) (uniformPartition u (2 ^ n))) atTop U := by
    simpa only [eulerProduct_eq_eulerProd] using (leftBrownian_spec (hG.shift s) β u).1
  have hEV : EulerL2.energy P V ≤ B * (u : ℝ) ^ 2 :=
    (hstep (Λ := u) (L := U) (le_add_self.trans hsu)
      ((hG.shift s).isEulerDriver β u) hVu).2
  have hEZ : EulerL2.energy P Z ≤ d * Real.exp (K * T) :=
    noise_past_energy_le hG β hd hK (le_self_add.trans hsu)
  change (∀ i j, MemLp (fun ω => R ω i j) 2 P) ∧ EulerL2.energy P R ≤ _
  refine ⟨fun i j => (EulerL2.memLp_indep_mul hind hV hZ i j).ae_eq
    (he.symm.mono fun _ hh => congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) hh), ?_⟩
  have he' : EulerL2.energy P R = EulerL2.energy P (fun ω => V ω * Z ω) :=
    integral_congr_ae (he.mono fun _ hh => congrArg (fun M => frobNorm M ^ 2) hh)
  rw [he']
  exact (EulerL2.energy_indep_mul_le hind hV hZ).trans
    ((mul_le_mul hEV hEZ (EulerL2.energy_nonneg Z) (mul_nonneg hB (sq_nonneg _))).trans_eq
      (mul_right_comm _ _ _))

end MatrixChaos.Noise
