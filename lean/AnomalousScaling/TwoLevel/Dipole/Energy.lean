module

public import AnomalousScaling.TwoLevel.Dipole.Representer
import AnomalousScaling.TwoLevel.Dipole.Harmonic
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicReplaceDirichlet
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestrictionZeroExtension
import Homogenization.Geometry.ConvexDomain

/-!
# Energy and shell bounds for the dual solution of the dipole density (09:374-380)

Existence of `φ ∈ H¹₀(□_m)` with `-Δφ = f`, the energy bound by the representer, and the bound on
the part of `□_m` away from `z'` by duality and the mean value property.
-/

public section

open MeasureTheory Homogenization Filter
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- `3^{-da} = ((3^a)^d)⁻¹`. -/
theorem azDipole_zpow_neg (d : ℕ) (a : ℤ) :
    (3 : ℝ) ^ (-((d : ℤ) * a)) = (((3 : ℝ) ^ a) ^ d)⁻¹ := by
  rw [zpow_neg, mul_comm, zpow_mul, zpow_natCast]

/-- The coefficient of the dipole density in terms of the side `3^a`. -/
theorem azDipole_coeff (d : ℕ) (a : ℤ) :
    12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * a)) = 12 / ((3 : ℝ) ^ a) ^ (d + 2) := by
  rw [show ((d : ℤ) + 2) = ((d + 2 : ℕ) : ℤ) by push_cast; ring, azDipole_zpow_neg, div_eq_mul_inv]

/-- `□_m` as a sup-norm ball. -/
theorem azDipole_originCube_eq_ball (d : ℕ) (m : ℤ) :
    openCubeSet (originCube d m) = Metric.ball (0 : Vec d) ((3 : ℝ) ^ m / 2) := by
  rw [← azDipole_cube_eq_ball, zero_vadd]

/-- `W' ⊆ □_m` and, more generally, the balls about `z'` used here lie in `□_m`. -/
theorem azDipole_ball_subset {z : Vec d} {m : ℤ} (hz : ‖z‖ ≤ 2 / 3 * (3 : ℝ) ^ (m - 2))
    {r : ℝ} (hr : r ≤ (3 : ℝ) ^ m / 3) :
    Metric.ball z r ⊆ openCubeSet (originCube d m) := by
  rw [azDipole_originCube_eq_ball]
  refine Metric.ball_subset_ball' ?_
  have h9 : (3 : ℝ) ^ (m - 2) = (3 : ℝ) ^ m / 9 := by
    rw [zpow_sub₀ (by norm_num)]; norm_num
  have : (0 : ℝ) < 3 ^ m := by positivity
  rw [dist_zero_right]
  linarith

/-- If `X ≤ a Y` and `Y² ≤ b X`, then `X ≤ a² b`. -/
private theorem azDipole_absorb {X Y a b : ℝ} (hX : 0 ≤ X) (hb : 0 ≤ b)
    (h1 : X ≤ a * Y) (h2 : Y ^ 2 ≤ b * X) : X ≤ a ^ 2 * b := by
  rcases hX.eq_or_lt with h | h
  · rw [← h]; positivity
  refine le_of_mul_le_mul_right ?_ h
  calc X * X = X ^ 2 := (sq X).symm
    _ ≤ (a * Y) ^ 2 := pow_le_pow_left₀ hX h1 2
    _ = a ^ 2 * Y ^ 2 := mul_pow _ _ _
    _ ≤ a ^ 2 * (b * X) := mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
    _ = a ^ 2 * b * X := by ring

/-- `|∇u|²` is integrable. -/
theorem azDipole_integrable_normSq {U : Set (Vec d)} (u : H1Function U) :
    IntegrableOn (fun x => vecNormSq (u.grad x)) U := by
  simp only [vecNormSq, vecDot]
  exact integrable_finsetSum _ fun i _ => (u.gradMemL2 i).integrable_mul (u.gradMemL2 i)

/-- `|∇u| ∈ L²`. -/
theorem azDipole_memLp_norm {U : Set (Vec d)} (u : H1Function U) :
    MemLp (fun x => Real.sqrt (vecNormSq (u.grad x))) 2 (volume.restrict U) := by
  have h := azDipole_integrable_normSq u
  refine (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable)).mpr ?_
  exact h.congr (Eventually.of_forall fun x =>
    (Real.sq_sqrt (vecNormSq_nonneg _)).symm)

/-- `‖∇u‖_{L¹(A)}² ≤ |A| ‖∇u‖²_{L²(A)}` for a part `A` of the domain. -/
theorem azDipole_sq_integral_norm_le {U A : Set (Vec d)} (u : H1Function U) (hA : A ⊆ U)
    {z : Vec d} {r : ℝ} (hr : 0 < r) (hAr : A ⊆ Metric.ball z (r / 2)) :
    (∫ x in A, Real.sqrt (vecNormSq (u.grad x))) ^ 2 ≤
      r ^ d * ∫ x in A, vecNormSq (u.grad x) := by
  have h := azDipole_sq_setIntegral_le (measure_ne_top_of_subset hAr measure_ball_lt_top.ne)
    ((azDipole_memLp_norm u).mono_measure (Measure.restrict_mono_set volume hA))
  simp only [Real.sq_sqrt (vecNormSq_nonneg _)] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun x => vecNormSq_nonneg _))
  rw [← azDipole_volume_real_ball z hr]
  exact measureReal_mono hAr measure_ball_lt_top.ne

/-- The energy bound (09:374). -/
theorem azDipole_energy {U : Set (Vec d)} {z : Vec d} {s : ℝ} (hs : 0 < s)
    (hW : Metric.ball z (s / 2) ⊆ U) {e : Vec d} (he : vecNormSq e = 1) (φ : H10Function U)
    (hφ : ∀ v : H10Function U,
      ∫ x in U, vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x) =
        ∫ x in Metric.ball z (s / 2), 12 / s ^ (d + 2) * vecDot e (x - z) * v x) :
    ∫ x in U, vecNormSq (φ.toH1Function.grad x) ≤ 9 / 4 / s ^ d := by
  have h1 : ∫ x in U, vecNormSq (φ.toH1Function.grad x) ≤
      3 / 2 / s ^ d * ∫ x in Metric.ball z (s / 2),
        Real.sqrt (vecNormSq (φ.toH1Function.grad x)) :=
    (hφ φ).le.trans ((le_abs_self _).trans (azDipole_abs_pairing_le hs hW φ he))
  have h2 := azDipole_sq_integral_norm_le φ.toH1Function hW hs subset_rfl
  have h3 : ∫ x in Metric.ball z (s / 2), vecNormSq (φ.toH1Function.grad x) ≤
      ∫ x in U, vecNormSq (φ.toH1Function.grad x) :=
    setIntegral_mono_set (azDipole_integrable_normSq _)
      (Eventually.of_forall fun x => vecNormSq_nonneg _) (Eventually.of_forall hW)
  refine (azDipole_absorb (integral_nonneg fun x => vecNormSq_nonneg _)
    (pow_nonneg hs.le d) h1 (h2.trans (mul_le_mul_of_nonneg_left h3 (pow_nonneg hs.le d)))).trans_eq
    ?_
  field_simp
  ring

/-- The bound on a dyadic shell (09:376-380), by duality and the mean value property. Here
`R = 3^{L'+t-1}` and `S` is any part of `□_m` outside the cube of side `R` about `z'`. -/
theorem azDipole_shell (d : ℕ) [NeZero d] :
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℤ) (z : Vec d), ‖z‖ ≤ 2 / 3 * (3 : ℝ) ^ (m - 2) →
      ∀ s R : ℝ, 0 < s → 3 * s ≤ R → R ≤ (3 : ℝ) ^ m →
      ∀ e : Vec d, vecNormSq e = 1 → ∀ φ : H10Function (openCubeSet (originCube d m)),
        (∀ v : H10Function (openCubeSet (originCube d m)),
          ∫ x in openCubeSet (originCube d m),
              vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x) =
            ∫ x in Metric.ball z (s / 2), 12 / s ^ (d + 2) * vecDot e (x - z) * v x) →
        ∀ S : Set (Vec d), MeasurableSet S → S ⊆ openCubeSet (originCube d m) →
          Disjoint S (Metric.ball z (R / 2)) →
            ∫ x in S, vecNormSq (φ.toH1Function.grad x) ≤ K / R ^ d := by
  obtain ⟨C, hC, hharm⟩ := azDipole_grad_sq_bound d
  refine ⟨9 / 4 * C, by positivity, ?_⟩
  intro m z hz s R hs hsR hRm e he
  set U := openCubeSet (originCube d m) with hUdef
  intro φ hφ S hS hSU hSR
  have hR : 0 < R := by linarith
  have hW : Metric.ball z (s / 2) ⊆ U := azDipole_ball_subset hz (by linarith)
  have hB : Metric.ball z (R / 3) ⊆ U := azDipole_ball_subset hz (by linarith)
  have hUc := isOpenBoundedConvexDomain_openCubeSet (originCube d m)
  have : IsFiniteMeasure (volume.restrict U) := hUc.isFiniteMeasure_restrict_volume
  have hg : MemVectorL2 U (S.indicator φ.toH1Function.grad) :=
    MemLp.indicator hS φ.toH1Function.grad_memVectorL2
  obtain ⟨v, hv⟩ :=
    Algsuperdiff.Section3.Provider.Diffusivity.Corrector.exists_h10Function_integral_vecDot_grad_eq
      hUc ⟨z, hW (Metric.mem_ball_self (half_pos hs))⟩ hg
  -- the equation of `v`, with the integral on `S`
  have hvS : ∀ ψ : H10Function U,
      ∫ x in U, vecDot (v.toH1Function.grad x) (ψ.toH1Function.grad x) =
        ∫ x in S, vecDot (φ.toH1Function.grad x) (ψ.toH1Function.grad x) := by
    intro ψ
    rw [hv ψ]
    have hind : (fun x => vecDot (S.indicator φ.toH1Function.grad x) (ψ.toH1Function.grad x)) =
        S.indicator fun x => vecDot (φ.toH1Function.grad x) (ψ.toH1Function.grad x) := by
      funext x
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, vecDot]
    rw [hind, setIntegral_indicator hS, Set.inter_eq_self_of_subset_right hSU]
  set A := ∫ x in S, vecNormSq (φ.toH1Function.grad x) with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => vecNormSq_nonneg _
  have hvi := azDipole_integrable_normSq v.toH1Function
  have hvA : ∫ x in U, vecNormSq (v.toH1Function.grad x) ≤ A := by
    have hφS : IntegrableOn (fun x => vecNormSq (φ.toH1Function.grad x)) S :=
      (azDipole_integrable_normSq _).mono_set hSU
    have hvS' : IntegrableOn (fun x => vecNormSq (v.toH1Function.grad x)) S := hvi.mono_set hSU
    have hcross : IntegrableOn
        (fun x => vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x)) S := by
      simp only [vecDot]
      refine IntegrableOn.mono_set (t := U) (integrable_finsetSum _ fun i _ => ?_) hSU
      exact (φ.toH1Function.gradMemL2 i).integrable_mul (v.toH1Function.gradMemL2 i)
    have h1 : ∫ x in S, 2 * vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x) ≤
        ∫ x in S, (vecNormSq (φ.toH1Function.grad x) + vecNormSq (v.toH1Function.grad x)) := by
      refine integral_mono (hcross.const_mul 2) (hφS.add hvS') fun x => ?_
      simp only [vecNormSq, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      linarith [sq_nonneg (φ.toH1Function.grad x i - v.toH1Function.grad x i)]
    rw [integral_const_mul, integral_add hφS hvS', ← hvS v] at h1
    have h2 : ∫ x in S, vecNormSq (v.toH1Function.grad x) ≤
        ∫ x in U, vecNormSq (v.toH1Function.grad x) :=
      setIntegral_mono_set hvi (Eventually.of_forall fun x => vecNormSq_nonneg _)
        (Eventually.of_forall hSU)
    change 2 * ∫ x in U, vecNormSq (v.toH1Function.grad x) ≤ A + _ at h1
    linarith
  -- testing the two equations with each other
  have hAv : A = ∫ x in Metric.ball z (s / 2), 12 / s ^ (d + 2) * vecDot e (x - z) * v x := by
    rw [← hφ v]
    have hsymm : ∀ a b : Vec d, vecDot a b = vecDot b a := fun a b =>
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [hsymm (φ.toH1Function.grad _) (v.toH1Function.grad _)]
    rw [hvS φ]
    rfl
  -- `v` is harmonic in the cube of side `2R/3`
  set B := Metric.ball z (R / 3) with hBdef
  have hweak : Algsuperdiff.Section4.Support.IsWeaklyHarmonicOn B
      (v.toH1Function.restrict Metric.isOpen_ball hB) := by
    intro ψ
    set Ψ := Algsuperdiff.Section4.Provider.ExcessDecay.h10ExtendToSuperset ψ
      measurableSet_ball hB with hΨ
    have hΨgrad : ∀ x, Ψ.toH1Function.grad x = B.indicator ψ.toH1Function.grad x := by
      intro x
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        exact Algsuperdiff.Section4.Provider.ExcessDecay.h10ZeroExtensionGrad_of_mem ψ hx
      · rw [Set.indicator_of_notMem hx]
        exact Algsuperdiff.Section4.Provider.ExcessDecay.h10ZeroExtensionGrad_of_not_mem ψ hx
    have hind : (fun x => vecDot (v.toH1Function.grad x) (Ψ.toH1Function.grad x)) =
        B.indicator fun x => vecDot (v.toH1Function.grad x) (ψ.toH1Function.grad x) := by
      funext x
      by_cases hx : x ∈ B
      · simp [hΨgrad, hx]
      · simp [hΨgrad, hx, vecDot]
    have h0 : ∫ x in S, vecDot (φ.toH1Function.grad x) (Ψ.toH1Function.grad x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have : x ∉ B := fun h => Set.disjoint_left.mp hSR hx
        (Metric.ball_subset_ball (by linarith) h)
      simp [hΨgrad, this, vecDot]
    have h := hvS Ψ
    rw [h0, hind, setIntegral_indicator measurableSet_ball,
      Set.inter_eq_self_of_subset_right hB] at h
    exact h
  have hWB : Metric.ball z (s / 2) ⊆ Metric.ball z (R / 6) :=
    Metric.ball_subset_ball (by linarith)
  have hBA : ∫ x in B, vecNormSq (v.toH1Function.grad x) ≤ A :=
    (setIntegral_mono_set hvi (Eventually.of_forall fun x => vecNormSq_nonneg _)
      (Eventually.of_forall hB)).trans hvA
  have hsup : ∀ᵐ x ∂volume.restrict (Metric.ball z (s / 2)),
      Real.sqrt (vecNormSq (v.toH1Function.grad x)) ≤ Real.sqrt (C / R ^ d * A) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWB (hharm z R hR _ hweak)] with x hx
    refine Real.sqrt_le_sqrt ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hBA (by positivity))
    have hi : ∀ i : Fin d, IntegrableOn (fun y => v.toH1Function.grad y i ^ 2) B := fun i =>
      IntegrableOn.mono_set (t := U) (v.toH1Function.gradMemL2 i).integrable_sq hB
    simp only [vecNormSq, vecDot, ← sq]
    rw [integral_finsetSum _ fun i _ => hi i, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hx i
  have : IsFiniteMeasure (volume.restrict (Metric.ball z (s / 2))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hL1 : ∫ x in Metric.ball z (s / 2), Real.sqrt (vecNormSq (v.toH1Function.grad x)) ≤
      s ^ d * Real.sqrt (C / R ^ d * A) := by
    refine (integral_mono_ae (((azDipole_memLp_norm v.toH1Function).mono_measure
      (Measure.restrict_mono_set volume hW)).integrable one_le_two)
      (integrable_const _) hsup).trans_eq ?_
    rw [setIntegral_const, azDipole_volume_real_ball z hs, smul_eq_mul]
  have hfin : A ≤ 3 / 2 * Real.sqrt (C / R ^ d * A) := by
    have h := (le_abs_self _).trans (azDipole_abs_pairing_le hs hW v he)
    rw [← hAv] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hL1 (by positivity)).trans_eq ?_)
    field_simp
  refine (azDipole_absorb hA0 (b := C / R ^ d) (by positivity) hfin
    (Real.sq_sqrt (by positivity)).le).trans_eq ?_
  ring

end AnomalousScaling.TwoLevel
