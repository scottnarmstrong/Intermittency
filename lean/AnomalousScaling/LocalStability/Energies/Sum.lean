module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.LocalStability.Collar.Expansion
public import AnomalousScaling.LocalStability.Whitney.Patch
import AnomalousScaling.LocalStability.Whitney.Geometry
import AnomalousScaling.LocalStability.Whitney.LayerVolume
import AnomalousScaling.Model.Core.Facts
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Three tools for the weighted energies

For AZ `sections/12-local-stability.tex:461-471`: the sum
`∑_{Q ∈ 𝒲} (|Q| / |W'|) 3^{(L'-l_Q)/8} ≤ C`, from Lemma `l.loc.partition`(d); the
Cauchy–Schwarz inequality for a measure with a density; and the expansions of `R² X²` and `R⁴`,
by Lemma `l.root.calculus`.
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling.LocalStability.Whitney AnomalousScaling.Root.Algebra
open scoped ENNReal Pointwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- `∑_{Q ∈ 𝒲} (|Q| / |W'|) 3^{(L'-l_Q)/8} ≤ C` for the grandchild `W' = z + □_{L'}`. -/
theorem exists_locEnergies_whitney_sum_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : Vec d) (L : ℤ),
      ∑' Q : whitneyCubes (cube z L) L, ENNReal.ofReal (cubeVolume Q.1 /
          (volume (cube z L)).toReal * (3 : ℝ) ^ (((L - Q.1.scale : ℤ) : ℝ) / 8)) ≤
        ENNReal.ofReal C := by
  obtain ⟨C₀, hC₀⟩ := whitney_partition_d d
  set C : ℝ := max C₀ 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  refine ⟨C, hC0, fun z L ↦ ?_⟩
  have hcube : cube z L = translateSet z (openCubeSet (originCube d L)) := by
    ext y
    rw [mem_translateSet_iff_sub_mem, cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      neg_add_eq_sub]
  have hdom := cube_isDomain z L
  set V : ℝ := (volume (cube z L)).toReal with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (hdom.1.measure_pos volume hdom.2.2).ne'
    hdom.2.1.measure_lt_top.ne
  set f : whitneyCubes (cube z L) L → ℝ≥0∞ := fun Q ↦ ENNReal.ofReal (cubeVolume Q.1 / V *
    (3 : ℝ) ^ (((L - Q.1.scale : ℤ) : ℝ) / 8)) with hf
  set g : whitneyCubes (cube z L) L → ℕ := fun Q ↦ (L - 1 - Q.1.scale).toNat with hg
  set r : ℝ := (3 : ℝ) ^ (-(7 / 8) : ℝ) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_three _
  have hr2 : r ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ 3 ^ (7 / 8 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0)
        (Real.rpow_nonneg zero_le_three _) ?_
      rw [← Real.rpow_mul_natCast zero_le_three]
      norm_num
    rw [hr, Real.rpow_neg zero_le_three, one_div]
    exact inv_anti₀ two_pos h2
  have hfiber : ∀ k : ℕ, ∑' Q : g ⁻¹' {k}, f Q.1 ≤ ENNReal.ofReal (C * r ^ (k + 1)) := fun k ↦ by
    set l : ℤ := L - 1 - k with hl
    have hsc : ∀ Q : g ⁻¹' {k}, Q.1.1.scale = l := fun Q ↦ by
      have h1 : (L - 1 - Q.1.1.scale).toNat = k := Q.2
      have h2 := whitney_scale_le Q.1.2
      omega
    set a : ℝ := V⁻¹ * (3 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 8) with ha
    have ha0 : 0 ≤ a := mul_nonneg (inv_nonneg.2 hV0.le) (Real.rpow_nonneg zero_le_three _)
    have hterm : ∀ Q : g ⁻¹' {k},
        f Q.1 = ENNReal.ofReal a * ENNReal.ofReal (cubeVolume Q.1.1) := fun Q ↦ by
      have h1 : L - l = ((k + 1 : ℕ) : ℤ) := by
        push_cast
        omega
      rw [← ENNReal.ofReal_mul ha0, hf]
      simp only [hsc Q, h1, ha, Int.cast_natCast]
      congr 1
      ring
    set e : g ⁻¹' {k} → {Q | Q ∈ whitneyCubes (translateSet z (openCubeSet (originCube d L))) L ∧
        Q.scale = l} := fun Q ↦ ⟨Q.1.1, hcube ▸ Q.1.2, hsc Q⟩ with he
    have hinj : Function.Injective e := fun Q Q' h ↦
      Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1) h))
    have hvol : ∑' Q : g ⁻¹' {k}, ENNReal.ofReal (cubeVolume Q.1.1) ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (l - L) * V) := by
      refine (ENNReal.tsum_comp_le_tsum_of_injective hinj
        (fun Q ↦ ENNReal.ofReal (cubeVolume Q.1))).trans ((hC₀ z L l).trans
        (ENNReal.ofReal_le_ofReal ?_))
      rw [← hcube]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (zpow_nonneg zero_le_three _)) hV0.le
    rw [tsum_congr hterm, ENNReal.tsum_mul_left]
    refine (mul_le_mul' le_rfl hvol).trans_eq ?_
    rw [← ENNReal.ofReal_mul ha0]
    congr 1
    have h1 : (3 : ℝ) ^ (l - L) = (3 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_intCast]
      congr 1
      rw [hl]
      push_cast
      ring
    have h2 : (3 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 8) * (3 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) =
        r ^ (k + 1) := by
      rw [← Real.rpow_add three_pos, hr, ← Real.rpow_mul_natCast zero_le_three]
      congr 1
      ring
    rw [h1, ← h2, ha]
    field_simp
  change ∑' Q, f Q ≤ _
  rw [← ENNReal.tsum_fiberwise f g]
  refine (ENNReal.tsum_le_tsum hfiber).trans ?_
  have hgeo : Summable fun k : ℕ ↦ C * (1 / 2) ^ (k + 1) := by
    simp only [pow_succ']
    exact (summable_geometric_two.mul_left _).mul_left _
  refine (ENNReal.tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr2 _) hC0)).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hC0 (by positivity)) hgeo]
  simp only [pow_succ']
  rw [tsum_mul_left, tsum_mul_left, tsum_geometric_two]
  congr 1
  ring

/-- The Cauchy–Schwarz inequality for the measure `ρ dμ`. -/
theorem lintegral_locEnergies_cauchy_schwarz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ρ R X : Ω → ℝ≥0∞} (hρ : AEMeasurable ρ μ) (hR : AEMeasurable R μ) (hX : AEMeasurable X μ)
    {A B : ℝ≥0∞} (hA : ∫⁻ ω, ρ ω * R ω ^ 4 ∂μ ≤ A) (hB : ∫⁻ ω, ρ ω * X ω ^ 4 ∂μ ≤ B) :
    ∫⁻ ω, ρ ω * (R ω ^ 2 * X ω ^ 2) ∂μ ≤ A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) := by
  have hhalf : ∀ x : ℝ≥0∞, x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := fun x ↦ by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num), add_halves,
      ENNReal.rpow_one]
  have hsq : ∀ (x y : ℝ≥0∞), (x ^ (1 / 2 : ℝ) * y ^ 2) ^ (2 : ℝ) = x * y ^ 4 := fun x y ↦ by
    rw [ENNReal.rpow_two, mul_pow, sq (x ^ (1 / 2 : ℝ)), hhalf, ← pow_mul]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun ω ↦ ρ ω ^ (1 / 2 : ℝ) * R ω ^ 2) (g := fun ω ↦ ρ ω ^ (1 / 2 : ℝ) * X ω ^ 2)
    ((hρ.pow_const (1 / 2 : ℝ)).mul (hR.pow_const (2 : ℕ)))
    ((hρ.pow_const (1 / 2 : ℝ)).mul (hX.pow_const (2 : ℕ)))
  simp only [Pi.mul_apply, hsq] at h
  refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) (h.trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hA (by norm_num))
      (ENNReal.rpow_le_rpow hB (by norm_num))))
  rw [mul_mul_mul_comm, hhalf]

section Expansion

variable {Ω Atom : Type*} {m : MeasurableSpace Ω} {μ : @Measure Ω m}
  {outside : MeasurableSpace Ω} {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
  {CX p : ℝ} {profile : ℕ → ℝ≥0∞} {degR degX deg : ℕ} {R X : Ω → ℝ≥0∞} {BR BX : ℝ≥0∞}

/-- The products formed in the proof of Proposition `p.loc.energies` (`12:401-403`): `R² X²` and
`R⁴` have expansions at the order `8p` of rate at most `32`. -/
theorem HasLocExpansion.locEnergies_products_of_one_le [@IsProbabilityMeasure Ω m μ] (hout : outside ≤ m)
    (hp : 1 ≤ p)
    (hR : HasLocExpansion μ outside countExp error CX profile degR 3
      (ENNReal.ofReal (2 ^ 10 * p)) R BR)
    (h4 : 4 * degR ≤ deg) (h22 : 2 * degR + 2 * degX ≤ deg) :
    HasLocExpansion μ outside countExp error CX profile deg 32 (ENNReal.ofReal (8 * p))
        (fun ω ↦ R ω ^ 4) (BR ^ 4) ∧
      (HasLocExpansion μ outside countExp error CX profile degX 0
          (ENNReal.ofReal (2 ^ 10 * p)) X BX →
        HasLocExpansion μ outside countExp error CX profile deg 32 (ENNReal.ofReal (8 * p))
          (fun ω ↦ R ω ^ 2 * X ω ^ 2) (BR ^ 2 * BX ^ 2)) := by
  have hq8 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (8 * p) := ENNReal.one_le_ofReal.2 (by linarith only [hp])
  have hq16 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (16 * p) :=
    ENNReal.one_le_ofReal.2 (by linarith only [hp])
  have hmul : ∀ (n a : ℝ), 0 ≤ n →
      ENNReal.ofReal n * ENNReal.ofReal (a * p) = ENNReal.ofReal (n * a * p) := fun n a hn ↦ by
    rw [← ENNReal.ofReal_mul hn, mul_assoc]
  have hle : ∀ a : ℝ, a ≤ 2 ^ 10 → ENNReal.ofReal (a * p) ≤ ENNReal.ofReal (2 ^ 10 * p) :=
    fun a ha ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ha (zero_le_one.trans hp))
  have h32 : (((1 : ℕ) : ℝ≥0∞) + 1) * ENNReal.ofReal (16 * p) ≤ ENNReal.ofReal (2 ^ 10 * p) := by
    rw [Nat.cast_one, one_add_one_eq_two, ← ENNReal.ofReal_ofNat, hmul _ _ zero_le_two]
    exact hle _ (by norm_num)
  have h16 : 2 * ENNReal.ofReal (8 * p) = ENNReal.ofReal (16 * p) := by
    rw [← ENNReal.ofReal_ofNat, hmul _ _ zero_le_two]
    norm_num
  constructor
  · have h4q : (((3 : ℕ) : ℝ≥0∞) + 1) * ENNReal.ofReal (8 * p) ≤
        ENNReal.ofReal (2 ^ 10 * p) := by
      rw [show (((3 : ℕ) : ℝ≥0∞) + 1) = ENNReal.ofReal 4 by norm_num, hmul _ _ (by norm_num)]
      exact hle _ (by norm_num)
    exact (HasLocExpansion.pow hout hq8 ENNReal.ofReal_ne_top 3
      (hR.mono (ae_of_all _ fun _ ↦ le_rfl) le_rfl le_rfl h4q le_rfl)).mono
      (ae_of_all _ fun _ ↦ le_rfl) h4 (by norm_num) le_rfl le_rfl
  · intro hX
    have hR2 := HasLocExpansion.pow hout hq16 ENNReal.ofReal_ne_top 1
      (hR.mono (ae_of_all _ fun _ ↦ le_rfl) le_rfl le_rfl h32 le_rfl)
    have hX2 := HasLocExpansion.pow hout hq16 ENNReal.ofReal_ne_top 1
      (hX.mono (ae_of_all _ fun _ ↦ le_rfl) le_rfl le_rfl h32 le_rfl)
    rw [← h16] at hR2 hX2
    exact (HasLocExpansion.mul hout hq8 ENNReal.ofReal_ne_top hR2 hX2).mono
      (ae_of_all _ fun _ ↦ le_rfl) (by omega) (by norm_num) le_rfl le_rfl

/-- The order-two specialization. -/
theorem HasLocExpansion.locEnergies_products [@IsProbabilityMeasure Ω m μ] (hout : outside ≤ m)
    (hp : 2 ≤ p)
    (hR : HasLocExpansion μ outside countExp error CX profile degR 3
      (ENNReal.ofReal (2 ^ 10 * p)) R BR)
    (h4 : 4 * degR ≤ deg) (h22 : 2 * degR + 2 * degX ≤ deg) :
    HasLocExpansion μ outside countExp error CX profile deg 32 (ENNReal.ofReal (8 * p))
        (fun ω ↦ R ω ^ 4) (BR ^ 4) ∧
      (HasLocExpansion μ outside countExp error CX profile degX 0
          (ENNReal.ofReal (2 ^ 10 * p)) X BX →
        HasLocExpansion μ outside countExp error CX profile deg 32 (ENNReal.ofReal (8 * p))
          (fun ω ↦ R ω ^ 2 * X ω ^ 2) (BR ^ 2 * BX ^ 2)) :=
  HasLocExpansion.locEnergies_products_of_one_le hout (one_le_two.trans hp) hR h4 h22

end Expansion

end AnomalousScaling.LocalStability
