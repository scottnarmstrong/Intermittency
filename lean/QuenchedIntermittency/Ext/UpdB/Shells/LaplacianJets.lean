module

public import QuenchedIntermittency.Frozen.Defs.IsLaplacianShell
import QuenchedIntermittency.Ext.UpdB.Shells.LaplacianRegularity
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Compactness of the classical part of the Laplacian potential

The potentials and their first two derivatives converge locally uniformly
along one subsequence. Coordinate bounds control the operator norms in the
finite-dimensional spaces of multilinear maps.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions
open scoped NNReal

namespace QuenchedIntermittency

private noncomputable def potentialJetCoords (d k : ℕ) :
    (Vec d [×k]→L[ℝ] ℝ) →L[ℝ] ((Fin k → Fin d) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ContinuousMultilinearMap.apply ℝ _ ℝ (fun l ↦ Pi.single (i l) 1)

private theorem potentialJetCoords_injective (d k : ℕ) :
    Function.Injective (potentialJetCoords d k) := by
  intro f g h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ ↦ Pi.basisFun ℝ (Fin d))
  intro i
  simp only [Pi.basisFun_apply]
  exact congrFun h i

private theorem potentialJetCoords_control (d k : ℕ) :
    ∃ C : ℝ≥0, AntilipschitzWith C (potentialJetCoords d k) := by
  let e := potentialJetCoords d k
  let : FiniteDimensional ℝ (Vec d [×k]→L[ℝ] ℝ) :=
    FiniteDimensional.of_injective e.toLinearMap (potentialJetCoords_injective d k)
  obtain ⟨C, -, hC⟩ :=
    e.toLinearMap.injective_iff_antilipschitz.mp (potentialJetCoords_injective d k)
  exact ⟨C, hC⟩

private theorem potentialJet_norm_le {d k : ℕ} {C : ℝ≥0} {B : ℝ}
    (hC : AntilipschitzWith C (potentialJetCoords d k)) (hB : 0 ≤ B)
    (f : Vec d [×k]→L[ℝ] ℝ) (hf : ∀ i : Fin k → Fin d, |f (fun l ↦ Pi.single (i l) 1)| ≤ B) :
    ‖f‖ ≤ (C : ℝ) * B := by
  have hh := hC.le_mul_dist f 0
  rw [map_zero, dist_zero_right, dist_zero_right] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hB).2
    (fun i ↦ by rw [Real.norm_eq_abs]; exact hf i)) C.coe_nonneg)

private theorem potentialJet_lipschitz {d k : ℕ} {C K : ℝ≥0}
    (hC : AntilipschitzWith C (potentialJetCoords d k)) (f : Vec d → Vec d [×k]→L[ℝ] ℝ)
    (hf : ∀ i : Fin k → Fin d, LipschitzWith K (fun x ↦ f x (fun l ↦ Pi.single (i l) 1))) :
    LipschitzWith (C * K) f := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ (hC.le_mul_dist (f x) (f y)).trans ?_
  rw [NNReal.coe_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
  exact (dist_pi_le_iff (by positivity)).2 fun i ↦ (hf i).dist_le_mul x y

/-- Uniform bounds on the jet and a common Lipschitz bound for the Hessian
entries give subsequential convergence of the classical jet of each entry. -/
theorem exists_shellPotential_jet_subseq {d : ℕ} (m : ℕ → Vec d → Mat d)
    (hm : ∀ n a b, ContDiff ℝ 2 (fun x ↦ m n x a b)) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ n k, k ≤ 2 → ∀ (i : Fin k → Fin d) a b x,
      |iteratedFDeriv ℝ k (fun y ↦ m n y a b) x (fun l ↦ Pi.single (i l) 1)| ≤ B)
    (K : ℝ≥0)
    (hLip : ∀ n (i : Fin 2 → Fin d) a b, LipschitzWith K (fun x ↦
      iteratedFDeriv ℝ 2 (fun y ↦ m n y a b) x (fun l ↦ Pi.single (i l) 1))) :
    ∃ (v : Vec d → Mat d) (τ : ℕ → ℕ), StrictMono τ ∧
      (∀ a b, ContDiff ℝ 2 (fun x ↦ v x a b)) ∧
      ∀ k, k ≤ 2 → ∀ a b x,
        Tendsto (fun n ↦ iteratedFDeriv ℝ k (fun y ↦ m (τ n) y a b) x) atTop
          (𝓝 (iteratedFDeriv ℝ k (fun y ↦ v y a b) x)) := by
  classical
  choose C hC using potentialJetCoords_control d
  let E (k : ℕ) := Vec d [×k]→L[ℝ] ℝ
  let V := (k : Fin 3) → Fin d → Fin d → E k.val
  let F (n : ℕ) (x : Vec d) : V :=
    fun k a b ↦ iteratedFDeriv ℝ k.val (fun y ↦ m n y a b) x
  let : ∀ k : Fin 3, FiniteDimensional ℝ (E k.val) := fun k ↦
    FiniteDimensional.of_injective (potentialJetCoords d k.val).toLinearMap
      (potentialJetCoords_injective d k.val)
  have hnorm (n k : ℕ) (hk : k ≤ 2) (a b : Fin d) (x : Vec d) :
      ‖iteratedFDeriv ℝ k (fun y ↦ m n y a b) x‖ ≤ (C k : ℝ) * B :=
    potentialJet_norm_le (hC k) hB _ (fun i ↦ hbound n k hk i a b x)
  let A : ℝ≥0 := C 0 + C 1 + C 2
  have hCA (k : ℕ) (hk : k ≤ 2) : C k ≤ A := by
    interval_cases k
    · exact (le_self_add : C 0 ≤ C 0 + C 1).trans le_self_add
    · exact (le_add_self : C 1 ≤ C 0 + C 1).trans le_self_add
    · exact le_add_self
  have hFn (n : ℕ) (x : Vec d) : ‖F n x‖ ≤ (A : ℝ) * B := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b ↦ ?_
    have hk : k.val ≤ 2 := by omega
    exact (hnorm n k.val hk a b x).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hCA k.val hk) hB)
  let L : ℝ≥0 := A * (B.toNNReal + K)
  have hF (n : ℕ) : LipschitzWith L (F n) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦
      (dist_pi_le_iff (by positivity)).2 fun k ↦
      (dist_pi_le_iff (by positivity)).2 fun a ↦
      (dist_pi_le_iff (by positivity)).2 fun b ↦ ?_
    by_cases hk : k.val < 2
    · have hderiv (z : Vec d) := (hm n a b).ftaylorSeries.fderiv k.val
        (by exact_mod_cast hk) z
      have hl : LipschitzWith (C (k.val + 1) * B.toNNReal)
          (fun z ↦ F n z k a b) := by
        apply lipschitzWith_of_nnnorm_fderiv_le (fun z ↦ (hderiv z).differentiableAt)
        intro z
        rw [(hderiv z).fderiv]
        change ‖(iteratedFDeriv ℝ (k.val + 1) (fun u ↦ m n u a b) z).curryLeft‖₊ ≤ _
        have he : ‖(iteratedFDeriv ℝ (k.val + 1) (fun u ↦ m n u a b) z).curryLeft‖₊ =
            ‖iteratedFDeriv ℝ (k.val + 1) (fun u ↦ m n u a b) z‖₊ :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k.val + 1) ↦ Vec d) ℝ).nnnorm_map _
        rw [he]
        exact_mod_cast (show ‖iteratedFDeriv ℝ (k.val + 1) (fun u ↦ m n u a b) z‖ ≤
          ((C (k.val + 1) * B.toNNReal : ℝ≥0) : ℝ) by
          simpa only [NNReal.coe_mul, Real.coe_toNNReal _ hB] using
            hnorm n (k.val + 1) (by omega) a b z)
      refine (hl.weaken ?_).dist_le_mul x y
      exact mul_le_mul' (hCA _ (by omega)) (le_self_add)
    · have hk' : k.val = 2 := by omega
      have hl : LipschitzWith (C k.val * K) (fun z ↦ F n z k a b) := by
        dsimp only [F]
        rw [hk']
        exact potentialJet_lipschitz (hC 2) _ (fun i ↦ hLip n i a b)
      refine (hl.weaken ?_).dist_le_mul x y
      exact mul_le_mul' (hCA _ (by omega)) (le_add_self)
  obtain ⟨U, τ, hτ, hU⟩ := exists_shellPotential_locallyUniform_subseq F _ L hFn hF
  let p (x : Vec d) (a b : Fin d) : FormalMultilinearSeries ℝ (Vec d) ℝ :=
    fun k ↦ if hk : k < 3 then U x ⟨k, hk⟩ a b else 0
  let v (x : Vec d) : Mat d := Matrix.of fun a b ↦ (p x a b 0).curry0
  let e (k : ℕ) (hk : k < 3) (a b : Fin d) : C(V, E k) :=
    ⟨fun u ↦ u ⟨k, hk⟩ a b, (continuous_apply b).comp
      ((continuous_apply a).comp (continuous_apply (⟨k, hk⟩ : Fin 3)))⟩
  let f (n : ℕ) : C(Vec d, V) := ⟨F (τ n), (hF (τ n)).continuous⟩
  have hlim (k : ℕ) (hk : k < 3) (a b : Fin d) :
      Tendsto (fun n ↦ (e k hk a b).comp (f n)) atTop (𝓝 ((e k hk a b).comp U)) :=
    ((e k hk a b).continuous_postcomp.tendsto U).comp hU
  have hpoint (k : ℕ) (hk : k < 3) (a b : Fin d) (x : Vec d) :
      Tendsto (fun n ↦ iteratedFDeriv ℝ k (fun y ↦ m (τ n) y a b) x) atTop (𝓝 (p x a b k)) :=
    by
      rw [show p x a b k = U x ⟨k, hk⟩ a b by simp only [p, dite_eq_left hk]]
      exact ((ContinuousMap.evalCLM ℝ x : C(Vec d, E k) →L[ℝ] E k).continuous.tendsto _).comp (hlim k hk a b)
  have htaylor (a b : Fin d) : HasFTaylorSeriesUpTo 2 (fun x ↦ v x a b) (fun x ↦ p x a b) := by
    refine ⟨fun _ ↦ rfl, ?_, ?_⟩
    · intro k hk x
      have hk₂ : k < 2 := by exact_mod_cast hk
      have hk₃ : k + 1 < 3 := by omega
      let c : C(E (k + 1), Vec d →L[ℝ] E k) :=
        ⟨fun q ↦ q.curryLeft, (continuousMultilinearCurryLeftEquiv ℝ _ ℝ).continuous⟩
      let W := Vec d →L[ℝ] E k
      let F' (n : ℕ) : C(Vec d, W) := c.comp ((e (k + 1) hk₃ a b).comp (f n))
      let u' : C(Vec d, W) := c.comp ((e (k + 1) hk₃ a b).comp U)
      have hh : Tendsto F' atTop (𝓝 u') :=
        (c.continuous_postcomp.tendsto _).comp (hlim (k + 1) hk₃ a b)
      have hu := (ContinuousMap.tendsto_iff_tendstoLocallyUniformly
        (α := Vec d) (β := W) (p := (atTop : Filter ℕ)) (F := F') (f := u')).mp hh
      simp only [p, dite_eq_left (show k < 3 by omega), dite_eq_left hk₃]
      refine hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
        (f := fun n x ↦ iteratedFDeriv ℝ k (fun y ↦ m (τ n) y a b) x)
        (tendstoLocallyUniformlyOn_univ.mpr hu) (fun n z _ ↦ ?_) ?_ (Set.mem_univ x)
      · exact (hm (τ n) a b).ftaylorSeries.fderiv k hk z
      · intro z _
        simpa only [p, dite_eq_left (show k < 3 by omega)] using hpoint k (by omega) a b z
    · intro k hk
      have hk₂ : k ≤ 2 := by exact_mod_cast hk
      have hk₃ : k < 3 := by omega
      simp only [p, dite_eq_left hk₃]
      exact ((e k hk₃ a b).comp U).continuous
  refine ⟨v, τ, hτ, fun a b ↦ ?_, fun k hk a b x ↦ ?_⟩
  · exact ⟨_, htaylor a b⟩
  · rw [← (htaylor a b).eq_iteratedFDeriv (by exact_mod_cast hk) x]
    exact hpoint k (by omega) a b x

end QuenchedIntermittency
