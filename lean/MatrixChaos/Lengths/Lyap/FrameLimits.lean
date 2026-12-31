module

public import MatrixChaos.Lengths.Lyap.PrincipalMinors
import MatrixChaos.Lengths.Law.Frames
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # From coordinate wedge exponents to individual singular-value exponents -/

public section

open Filter Matrix
open scoped NNReal Topology

namespace MatrixChaos.Lengths

variable {d k : ℕ}

private theorem lyapLogProd (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsUnit A.det) (hkd : k ≤ d) :
    Real.log (∏ i : Fin k, A.toEuclideanLin.singularValues i ^ 2) =
      2 * ∑ i : Fin k, Real.log (A.toEuclideanLin.singularValues i) := by
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (lyapSingularValues_pos A hA
    (i.isLt.trans_le hkd)).ne'), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.log_pow]; norm_num

private theorem lyapTendsto_logProd {A : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ t, IsUnit (A t).det) (hkd : k ≤ d) {a : ℝ}
    (hframe : ∀ s : Finset (Fin d), ∀ hs : s.card = k,
      Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ *
        Real.log (wedgeNorm fun i => (A t)ᵀ *ᵥ lyapCoordinateFrame s hs i)) atTop (𝓝 a)) :
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ *
      ∑ i : Fin k, Real.log ((A t).toEuclideanLin.singularValues i)) atTop (𝓝 a) := by
  classical
  let S := (Finset.univ : Finset (Fin d)).powersetCard k
  have hS : S.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hkd)
  obtain ⟨s₀, hs₀⟩ := hS
  have hU : (Finset.univ : Finset S).Nonempty := ⟨⟨s₀, hs₀⟩, Finset.mem_univ _⟩
  let C : ℝ := S.card
  have hC : 0 < C := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s₀, hs₀⟩)
  let V (t : ℝ≥0) (s : S) := wedgeNorm (fun i =>
    (A t)ᵀ *ᵥ lyapCoordinateFrame s.val (Finset.mem_powersetCard.mp s.property).2 i)
  have hV (t : ℝ≥0) (s : S) : 0 < V t s :=
    wedgeNorm_mulVec_pos (by simpa using hA t) (lyapCoordinateFrame_orthonormal _ _)
  let L (t : ℝ≥0) := Finset.univ.sup' hU fun s => (t : ℝ)⁻¹ * Real.log (V t s)
  let B (t : ℝ≥0) := (t : ℝ)⁻¹ * ∑ i : Fin k, Real.log ((A t).toEuclideanLin.singularValues i)
  let R (t : ℝ≥0) := (t : ℝ)⁻¹ * Real.log C / 2
  have hL : Tendsto L atTop (𝓝 a) := by
    simpa only [Finset.sup'_const] using
      (Tendsto.finset_sup'_nhds_apply hU fun s _ =>
        hframe s.val (Finset.mem_powersetCard.mp s.property).2)
  have hR : Tendsto R atTop (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    simpa [R] using ((tendsto_inv_atTop_zero.comp hc).mul_const (Real.log C)).div_const 2
  have hbounds : ∀ᶠ t : ℝ≥0 in atTop, L t - R t ≤ B t ∧ B t ≤ L t + R t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    let p : ℝ := ∏ i : Fin k, (A t).toEuclideanLin.singularValues i ^ 2
    have hp : 0 < p :=
      Finset.prod_pos fun i _ => pow_pos (lyapSingularValues_pos _ (hA t) (i.isLt.trans_le hkd)) _
    have ht' : 0 < (t : ℝ) := ht
    have hti := (inv_nonneg.mpr ht'.le)
    have hlog := lyapLogProd (A t) (hA t) hkd
    change Real.log p = _ at hlog
    obtain ⟨hlo, hhi⟩ := lyapSum_coordinate_sq_bounds (A t) hkd
    change p ≤ ∑ s : S, V t s ^ 2 at hlo
    change (∑ s : S, V t s ^ 2) ≤ C * p at hhi
    obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' hU (fun j => (t : ℝ)⁻¹ * Real.log (V t j))
    change L t = (t : ℝ)⁻¹ * Real.log (V t s) at hs
    have hsle (j : S) : V t j ≤ V t s := by
      have hj := Finset.le_sup' (fun j => (t : ℝ)⁻¹ * Real.log (V t j)) (Finset.mem_univ j)
      change (t : ℝ)⁻¹ * Real.log (V t j) ≤ L t at hj
      rw [hs] at hj
      exact (Real.log_le_log_iff (hV t j) (hV t s)).mp
        (le_of_mul_le_mul_left hj (inv_pos.mpr ht'))
    have hleft : V t s ^ 2 ≤ C * p :=
      (Finset.single_le_sum (f := fun j : S => V t j ^ 2)
        (fun j _ => sq_nonneg (V t j)) (Finset.mem_univ s)).trans hhi
    have hright : p ≤ C * V t s ^ 2 := hlo.trans <| calc
      _ ≤ ∑ _j : S, V t s ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hV t j).le (hsle j) _
      _ = _ := by simp [C, nsmul_eq_mul]
    have hl := Real.log_le_log (sq_pos_of_pos (hV t s)) hleft
    have hr := Real.log_le_log hp hright
    rw [Real.log_mul hC.ne' hp.ne', Real.log_pow, hlog] at hl
    rw [Real.log_mul hC.ne' (pow_ne_zero _ (hV t s).ne'), Real.log_pow, hlog] at hr
    have hl' := mul_le_mul_of_nonneg_left hl hti
    have hr' := mul_le_mul_of_nonneg_left hr hti
    dsimp only [B, R]
    rw [hs]
    push_cast at hl' hr'
    constructor <;> linarith only [hl', hr']
  have hl := hL.sub hR
  have hr := hL.add hR
  rw [sub_zero] at hl
  rw [add_zero] at hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-- If every coordinate frame has the prescribed volume exponent, successive differences
of the exponents give the limits for individual singular values. -/
theorem lyapTendsto_singularValues_of_frames {A : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ t, IsUnit (A t).det) (a : ℕ → ℝ) (ha : a 0 = 0)
    (hframe : ∀ k, 1 ≤ k → k ≤ d → ∀ s : Finset (Fin d), ∀ hs : s.card = k,
      Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ *
        Real.log (wedgeNorm fun i => (A t)ᵀ *ᵥ lyapCoordinateFrame s hs i)) atTop (𝓝 (a k))) :
    ∀ k < d, Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ *
      Real.log ((A t).toEuclideanLin.singularValues k)) atTop (𝓝 (a (k + 1) - a k)) := by
  have hprod (k : ℕ) (hk : k ≤ d) :
      Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ *
        ∑ i : Fin k, Real.log ((A t).toEuclideanLin.singularValues i)) atTop (𝓝 (a k)) := by
    cases k with
    | zero => simp [ha]
    | succ k => exact lyapTendsto_logProd hA hk (hframe (k + 1) (Nat.succ_pos k) hk)
  intro k hk
  apply ((hprod (k + 1) hk).sub (hprod k hk.le)).congr
  intro t
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  ring

end MatrixChaos.Lengths
