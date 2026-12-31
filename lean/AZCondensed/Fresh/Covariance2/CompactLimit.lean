module

public import AZCondensed.Fresh.AppShell.NestedScaling
import AZCondensed.Fresh.Covariance2.CompactIncrements
import AZCondensed.Fresh.Covariance.CubeGeometry
import AZCondensed.Fresh.Covariance.Limit
import AZCondensed.Fresh.AppShell.PointLaw
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Locally uniform convergence of the centred unit-shell solutions. -/

public section

open MeasureTheory Homogenization Filter Set BoundedContinuousFunction
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AZCondensed.Fresh.Covariance
open Algsuperdiff.Section5.Support (norm_le_matrixOperatorNorm)
open scoped ENNReal Pointwise Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

private theorem covariance_compact_geom_summable (C : ℝ) (N : ℕ) :
    Summable (fun n : ℕ ↦ C * (3 : ℝ) ^ (-(d : ℝ) * ((n + N : ℕ) : ℝ) / 2)) := by
  let r : ℝ := (3 : ℝ) ^ (-(d : ℝ) / 2)
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he (n : ℕ) : (3 : ℝ) ^ (-(d : ℝ) * (n : ℝ) / 2) = r ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hh (n : ℕ) : C * (3 : ℝ) ^ (-(d : ℝ) * ((n + N : ℕ) : ℝ) / 2) =
      (C * r ^ N) * r ^ n := by
    rw [he, pow_add]
    ring
  simpa only [hh] using (summable_geometric_of_lt_one hr₀ hr₁).mul_left (C * r ^ N)

private theorem covariance_restrict_to_compact_stronglyMeasurable (K : Set (Vec d))
    (hK : IsCompact K) (m : ℤ) (hKQ : K ⊆ cube (0 : Vec d) m) :
    letI : CompactSpace K := isCompact_iff_compactSpace.1 hK
    StronglyMeasurable (fun ω : ℤ → ShellField d ↦ mkOfCompact
      (⟨fun x : K ↦ oneShellTensorAt 0 m (ω 0) ⟨x.1, hKQ x.2⟩,
        (one_shell_tensor_at_continuous_ae_eq 0 m (ω 0)).1.comp
          (continuous_subtype_val.subtype_mk _)⟩ : C(K, Mat d))) := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let : SecondCountableTopology (Mat d) := by
    change SecondCountableTopology (Fin d → Fin d → ℝ)
    infer_instance
  let F (ω : ℤ → ShellField d) : C(K, Mat d) :=
    ⟨fun x : K ↦ oneShellTensorAt 0 m (ω 0) ⟨x.1, hKQ x.2⟩,
      (one_shell_tensor_at_continuous_ae_eq 0 m (ω 0)).1.comp (continuous_subtype_val.subtype_mk _)⟩
  have hm : Measurable F := ContinuousMap.measurable_iff_eval.2 fun x ↦
    (measurable_one_shell_tensor_at 0 m ⟨x.1, hKQ x.2⟩).comp (ShellField.measurable_shellCoordinate 0)
  exact Continuous.comp_stronglyMeasurable
    (ContinuousMap.isometryEquivBoundedOfCompact K (Mat d)).isometry.continuous hm.stronglyMeasurable

/-- Lemma 4.3 (locally uniform limit). The unit-shell solutions on the expanding centred cubes have
a continuous limit almost surely, uniformly on every compact set. -/
theorem one_shell_exists_locallyUniform_limit (M : ABKModel d) (γ cstar : ℝ)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) :
    ∃ W : (ℤ → ShellField d) → Vec d → Mat d,
      ∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
        ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
          ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
            dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε := by
  classical
  let K := CompactExhaustion.choice (Vec d)
  let μ := M.P.toMeasure
  obtain ⟨C, hC, hInc⟩ := one_shell_compact_increments (d := d)
  have hK (j : ℕ) : ∀ᶠ n : ℕ in atTop, K j ⊆ cube (0 : Vec d) (n : ℤ) := by
    filter_upwards [eventually_norm_le_cube_quarter_radius (K.isCompact j).isBounded] with n hn
    exact fun x hx ↦ (mem_cube_and_margin_of_norm_le 0 x n (by
      simpa only [sub_zero] using hn x hx)).1
  have htail (j : ℕ) := (hK j).and ((hInc γ cstar M hM hR).2 (K j) (K.isCompact j))
  choose N hN using fun j ↦ eventually_atTop.1 (htail j)
  let V (n : ℕ) (ω : ℤ → ShellField d) (x : Vec d) : Mat d :=
    if hx : x ∈ cube (0 : Vec d) (n : ℤ) then oneShellTensorAt 0 n (ω 0) ⟨x, hx⟩ else 0
  have hsub (j n : ℕ) : K j ⊆ cube (0 : Vec d) (n + N j : ℕ) :=
    (hN j (n + N j) (Nat.le_add_left _ _)).1
  let G (j n : ℕ) (ω : ℤ → ShellField d) : K j →ᵇ Mat d :=
    letI : CompactSpace (K j) := isCompact_iff_compactSpace.1 (K.isCompact j)
    mkOfCompact ⟨fun x : K j ↦ oneShellTensorAt 0 (n + N j : ℕ) (ω 0) ⟨x.1, hsub j n x.2⟩,
      (one_shell_tensor_at_continuous_ae_eq 0 (n + N j : ℕ) (ω 0)).1.comp
        (continuous_subtype_val.subtype_mk _)⟩
  have hG (j n ω) (x : K j) : G j n ω x = V (n + N j) ω x.1 := by
    dsimp only [G, V, mkOfCompact_apply, ContinuousMap.coe_mk]
    rw [dite_eq_left (hsub j n x.2)]
    rfl
  have hs (j : ℕ) : (∑' n, ∫⁻ ω, ‖G j (n + 1) ω - G j n ω‖ₑ ∂μ) ≠ ∞ := by
    let B := volume (K j + euclideanBall (0 : Vec d) 1)
    have hB : B ≠ ∞ := (measure_mono (add_subset_add_left
      (by simpa only [abs_one] using euclideanBall_subset_euclideanClosedBall_abs (0 : Vec d) (1 : ℝ)))).trans_lt
      ((K.isCompact j).add (isCompact_euclideanClosedBall (0 : Vec d) (by norm_num : (0 : ℝ) ≤ 1))).measure_lt_top |>.ne
    let r (n : ℕ) : ℝ := C * (3 : ℝ) ^ (-(d : ℝ) * ((n + N j : ℕ) : ℝ) / 2)
    have hbd (n : ℕ) : (∫⁻ ω, ‖G j (n + 1) ω - G j n ω‖ₑ ∂μ) ≤ B * ENNReal.ofReal (r n) := by
      refine le_trans (lintegral_mono fun ω ↦ ?_)
        ((hN j (n + N j) (Nat.le_add_left _ _)).2 (hsub j n))
      rw [enorm_eq_iSup_enorm]
      apply iSup_le
      intro x
      rw [← ofReal_norm]
      refine le_trans ?_ (le_iSup _ x)
      apply ENNReal.ofReal_le_ofReal
      change ‖G j (n + 1) ω x - G j n ω x‖ ≤ _
      have hshift : ((n + 1 + N j : ℕ) : ℤ) = ((n + N j : ℕ) : ℤ) + 1 := by omega
      have hchange (a b : ℤ) (hab : a = b) (ha : x.1 ∈ cube (0 : Vec d) a)
          (hb : x.1 ∈ cube (0 : Vec d) b) :
          oneShellTensorAt 0 a (ω 0) ⟨x.1, ha⟩ = oneShellTensorAt 0 b (ω 0) ⟨x.1, hb⟩ := by
        subst b
        rfl
      have he : G j (n + 1) ω x =
          oneShellTensorAt 0 (((n + N j : ℕ) : ℤ) + 1) (ω 0)
            ⟨x.1, covariance_shell_nested_center (by omega) (hsub j n x.2)⟩ :=
        hchange _ _ hshift _ _
      rw [he]
      exact norm_le_matrixOperatorNorm _
    have ht := ENNReal.tsum_le_tsum hbd
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ by positivity) (covariance_compact_geom_summable C (N j))] at ht
    exact (ht.trans_lt ((ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top).lt_top)).ne
  have hae := ae_existsUnique_locallyUniform_limit K V N G hG
    (fun j n ↦ (covariance_restrict_to_compact_stronglyMeasurable (K j) (K.isCompact j)
      (n + N j : ℕ) (hsub j n)).aestronglyMeasurable) hs
  let W (ω : ℤ → ShellField d) (x : Vec d) := limUnder atTop (fun n ↦ V n ω x)
  refine ⟨W, ?_⟩
  filter_upwards [hae] with ω hω
  obtain ⟨w, hw, _⟩ := hω
  have hwW : W ω = w := funext fun x ↦
    (hw.2.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)).limUnder_eq
  rw [hwW]
  refine ⟨hw.1, fun L hL ε hε ↦ ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformly_iff_forall_isCompact.1 hw.2) L hL) ε hε)] with n hn x hx
  simpa only [V, dite_eq_left x.2, dist_comm] using hn x.1 hx

end AZCondensed
