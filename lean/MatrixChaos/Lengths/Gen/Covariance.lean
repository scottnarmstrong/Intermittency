module

public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.chat
public import MatrixChaos.Frozen.Defs.chatAExpK
public import MatrixChaos.Frozen.Defs.tensorAExp
import MatrixChaos.Frozen.chat_apply
import MatrixChaos.Frozen.chat_contract
import MatrixChaos.Frozen.moments_of_hasCov_isoTensor
import MatrixChaos.Tensor.Gaussian.SecondMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quadratic covariance terms for the length and volume generators -/

public section

open MeasureTheory Matrix

namespace MatrixChaos.Lengths

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}
  {T : Fin d → Fin d → Fin d → Fin d → ℝ}

/-- Matrix coefficients `u · G v` of a field with covariance `T` are square integrable. -/
theorem memLp_dot_mulVec (h : HasCov P G T) (u v : Fin d → ℝ) :
    MemLp (fun ω => u ⬝ᵥ (G ω *ᵥ v)) 2 P :=
  memLp_finsetSum Finset.univ fun i _ =>
    (Tensor.memLp_mulVec_of_hasCov h v i).const_mul (u i)

/-- The covariance of two matrix coefficients `u · G v`, `w · G z` as a contraction of `T`. -/
theorem integral_dot_mulVec_mul_of_hasCov
    (h : HasCov P G T) (u v w z : Fin d → ℝ) :
    ∫ ω, (u ⬝ᵥ (G ω *ᵥ v)) * (w ⬝ᵥ (G ω *ᵥ z)) ∂P =
      ∑ j, ∑ i, ∑ l, ∑ k, u i * v j * (w k * z l) * T i j k l := by
  have hexpand (ω : Ω) :
      (u ⬝ᵥ (G ω *ᵥ v)) * (w ⬝ᵥ (G ω *ᵥ z)) =
        ∑ j, ∑ i, ∑ l, ∑ k, (u i * v j * (w k * z l)) * (G ω i j * G ω k l) := by
    simp only [dot_mulVec_eq_sum_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
  have hI (j i l k : Fin d) :
      Integrable (fun ω => (u i * v j * (w k * z l)) * (G ω i j * G ω k l)) P :=
    (Tensor.integrable_entry_mul_of_hasCov h i j k l).const_mul _
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => hI j i l k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun k _ => hI j i l k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => hI j i l k]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun k _ => hI j i l k]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul,
    Tensor.integral_entry_mul_of_hasCov h]

/-- Covariance of two matrix coefficients for a scalar multiple of `Ĉ`. -/
private theorem integral_dot_mulVec_mul_of_scaled_chat (hd : 2 ≤ d) {s : ℝ}
    (h : HasCov P G (fun i j k l => s * chat d i j k l)) (u v w z : Fin d → ℝ) :
    Integrable (fun ω => (u ⬝ᵥ (G ω *ᵥ v)) * (w ⬝ᵥ (G ω *ᵥ z))) P ∧
      ∫ ω, (u ⬝ᵥ (G ω *ᵥ v)) * (w ⬝ᵥ (G ω *ᵥ z)) ∂P =
        s / (((d : ℝ) - 1) * (d + 2)) *
          (((d : ℝ) + 1) * (u ⬝ᵥ w) * (v ⬝ᵥ z) -
            (u ⬝ᵥ z) * (v ⬝ᵥ w) - (u ⬝ᵥ v) * (w ⬝ᵥ z)) := by
  classical
  refine ⟨(memLp_dot_mulVec h u v).integrable_mul (memLp_dot_mulVec h w z), ?_⟩
  let D := ((d : ℝ) - 1) * (d + 2)
  rw [integral_dot_mulVec_mul_of_hasCov h]
  simp_rw [chat_apply hd]
  have hsplit (i j k l : Fin d) :
      u i * v j * (w k * z l) *
        (s * ((((d : ℝ) + 1) * (if i = k then 1 else 0) * (if j = l then 1 else 0)
          - (if i = l then 1 else 0) * (if j = k then 1 else 0)
          - (if i = j then 1 else 0) * (if k = l then 1 else 0)) / D)) =
      (s / D) * ((d : ℝ) + 1) * (if i = k then if j = l then u i * v j * (w k * z l) else 0 else 0) -
        (s / D) * (if j = k then if i = l then u i * v j * (w k * z l) else 0 else 0) -
        (s / D) * (if k = l then if i = j then u i * v j * (w k * z l) else 0 else 0) := by
    split_ifs <;> ring
  dsimp only [D] at hsplit
  simp only [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h₁ : (∑ j, ∑ i, ∑ l, ∑ k,
      if i = k then if j = l then u i * v j * (w k * z l) else 0 else 0) =
      (u ⬝ᵥ w) * (v ⬝ᵥ z) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [dotProduct_comm (u) w, mul_comm, dotProduct, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h₂ : (∑ j, ∑ i, ∑ l, ∑ k,
      if j = k then if i = l then u i * v j * (w k * z l) else 0 else 0) =
      (u ⬝ᵥ z) * (v ⬝ᵥ w) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [mul_comm, dotProduct, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h₃ : (∑ j, ∑ i, ∑ l, ∑ k,
      if k = l then if i = j then u i * v j * (w k * z l) else 0 else 0) =
      (u ⬝ᵥ v) * (w ⬝ᵥ z) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero, ← Finset.mul_sum, dotProduct, Finset.sum_mul]
  rw [h₁, h₂, h₃]
  change _ = (s / D) * _
  ring

/-- The expected quadratic term in `|(Id + G)e|^p` for a unit vector. -/
theorem integral_length_quadratic_of_isoTensor [IsProbabilityMeasure P]
    (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (h : HasCov P G (isoTensor d σS2 σΩ2)) (e : Fin d → ℝ) (he : e ⬝ᵥ e = 1) (p : ℝ) :
    Integrable (fun ω => (p / 2) * ((G ω *ᵥ e) ⬝ᵥ (G ω *ᵥ e)) +
      (p * (p - 2) / 2) * (e ⬝ᵥ (G ω *ᵥ e)) ^ 2) P ∧
    ∫ ω, (p / 2) * ((G ω *ᵥ e) ⬝ᵥ (G ω *ᵥ e)) +
      (p * (p - 2) / 2) * (e ⬝ᵥ (G ω *ᵥ e)) ^ 2 ∂P =
        tensorAExp d σS2 σΩ2 p := by
  have h₁ : Integrable (fun ω => (G ω *ᵥ e) ⬝ᵥ (G ω *ᵥ e)) P :=
    integrable_finsetSum _ fun i _ =>
      (Tensor.memLp_mulVec_of_hasCov h e i).integrable_mul (Tensor.memLp_mulVec_of_hasCov h e i)
  have h₂ : Integrable (fun ω => (e ⬝ᵥ (G ω *ᵥ e)) ^ 2) P := by
    rw [show (fun ω => (e ⬝ᵥ (G ω *ᵥ e)) ^ 2) =
        (fun ω => e ⬝ᵥ (G ω *ᵥ e)) * (fun ω => e ⬝ᵥ (G ω *ᵥ e)) from
      funext fun ω => pow_two _]
    exact (memLp_dot_mulVec h e e).integrable_mul (memLp_dot_mulVec h e e)
  obtain ⟨hb, hc⟩ := (moments_of_hasCov_isoTensor hd hS hΩ h).2.2.2 e he
  refine ⟨(h₁.const_mul _).add (h₂.const_mul _), ?_⟩
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _), integral_const_mul, integral_const_mul, hb, hc]
  simp only [tensorAExp, tensorA]
  ring

private theorem integral_mulVec_dot_self_of_scaled_chat (hd : 2 ≤ d) {s : ℝ}
    (h : HasCov P G (fun i j k l => s * chat d i j k l)) (u : Fin d → ℝ) :
    Integrable (fun ω => (G ω *ᵥ u) ⬝ᵥ (G ω *ᵥ u)) P ∧
      ∫ ω, (G ω *ᵥ u) ⬝ᵥ (G ω *ᵥ u) ∂P = s * (u ⬝ᵥ u) := by
  classical
  refine ⟨integrable_finsetSum _ fun i _ =>
    (Tensor.memLp_mulVec_of_hasCov h u i).integrable_mul
      (Tensor.memLp_mulVec_of_hasCov h u i), ?_⟩
  have he (ω : Ω) : (G ω *ᵥ u) ⬝ᵥ (G ω *ᵥ u) =
      ∑ i, ∑ j, ∑ l, (u j * u l) * (G ω i j * G ω i l) := by
    simp only [dotProduct, mulVec, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  have hI (i j l : Fin d) : Integrable
      (fun ω => (u j * u l) * (G ω i j * G ω i l)) P :=
    (Tensor.integrable_entry_mul_of_hasCov h i j i l).const_mul _
  calc
    _ = ∑ i, ∑ j, ∑ l, (s * (u j * u l)) * chat d i j i l := by
      simp_rw [he]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun l _ => hI i j l]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hI i j l]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun l _ => hI i j l]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_const_mul, Tensor.integral_entry_mul_of_hasCov h]
      ring
    _ = ∑ j, ∑ l, (s * (u j * u l)) * ∑ i, chat d i j i l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [(chat_contract hd).2.2.1, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, dotProduct]

/-- The expected quadratic term in the real power of the volume of a transformed
orthonormal frame. Here the covariance of the matrix increment is `s Ĉ`. -/
theorem integral_wedge_quadratic_of_scaled_chat (hd : 2 ≤ d) {s : ℝ}
    (h : HasCov P G (fun i j k l => s * chat d i j k l))
    {k : ℕ} (e : Fin k → Fin d → ℝ) (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0)
    (p : ℝ) :
    let m := fun a b ω => e a ⬝ᵥ (G ω *ᵥ e b)
    let q := fun ω => (p / 2) * (∑ a, (G ω *ᵥ e a) ⬝ᵥ (G ω *ᵥ e a)) -
      (p / 4) * (∑ a, ∑ b, (m a b ω + m b a ω) ^ 2) +
      (p ^ 2 / 2) * (∑ a, m a a ω) ^ 2
    Integrable q P ∧ (∫ ω, q ω ∂P) = s * chatAExpK d k p := by
  classical
  dsimp only
  let m := fun a b ω => e a ⬝ᵥ (G ω *ᵥ e b)
  let c := s / (((d : ℝ) - 1) * (d + 2))
  have hm (a b : Fin k) : MemLp (m a b) 2 P := memLp_dot_mulVec h (e a) (e b)
  have hp (a b f g : Fin k) : Integrable (fun ω => m a b ω * m f g ω) P :=
    (hm a b).integrable_mul (hm f g)
  have hc (a b f g : Fin k) :
      ∫ ω, m a b ω * m f g ω ∂P = c *
        (((d : ℝ) + 1) * (if a = f then 1 else 0) * (if b = g then 1 else 0) -
          (if a = g then 1 else 0) * (if b = f then 1 else 0) -
          (if a = b then 1 else 0) * (if f = g then 1 else 0)) := by
    simpa only [m, c, he] using (integral_dot_mulVec_mul_of_scaled_chat hd h
      (e a) (e b) (e f) (e g)).2
  have hI (a b : Fin k) : Integrable (fun ω => (m a b ω + m b a ω) ^ 2) P := by
    simpa only [← Pi.add_apply] using (hm a b |>.add (hm b a)).integrable_sq
  have hsym (a b : Fin k) :
      ∫ ω, (m a b ω + m b a ω) ^ 2 ∂P =
        c * (2 * d + (if a = b then 2 * ((d : ℝ) - 2) else 0)) := by
    have hsplit (ω : Ω) : (m a b ω + m b a ω) ^ 2 =
        m a b ω * m a b ω + 2 * (m a b ω * m b a ω) + m b a ω * m b a ω := by ring
    simp_rw [hsplit]
    have hA : Integrable (fun ω => m a b ω * m a b ω + 2 * (m a b ω * m b a ω)) P :=
      (hp a b a b).add ((hp a b b a).const_mul 2)
    rw [integral_add hA (hp b a b a),
      integral_add (hp a b a b) ((hp a b b a).const_mul 2), integral_const_mul]
    simp only [hc, ite_true]
    by_cases hab : a = b
    · subst b
      simp only [ite_true]
      ring
    · simp only [ite_eq_right hab, ite_eq_right (Ne.symm hab)]
      ring
  have hdg (a b : Fin k) :
      ∫ ω, m a a ω * m b b ω ∂P = c * ((if a = b then (d : ℝ) else 0) - 1) := by
    rw [hc]
    by_cases hab : a = b
    · subst b
      simp only [ite_true]
      ring
    · simp only [ite_true, ite_eq_right hab]
      ring
  have htr : (∫ ω, (∑ a, m a a ω) ^ 2 ∂P) = c * (k * ((d : ℝ) - k)) := by
    simp_rw [pow_two, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      hp a a b b]
    have hsum (a : Fin k) := integral_finsetSum Finset.univ fun b _ => hp a a b b
    simp_rw [hsum, hdg]
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  have henergy (a : Fin k) := integral_mulVec_dot_self_of_scaled_chat hd h (e a)
  have hE : Integrable (fun ω => ∑ a, (G ω *ᵥ e a) ⬝ᵥ (G ω *ᵥ e a)) P :=
    integrable_finsetSum _ fun a _ => (henergy a).1
  have hS : Integrable (fun ω => ∑ a, ∑ b, (m a b ω + m b a ω) ^ 2) P :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI a b
  have hT : Integrable (fun ω => (∑ a, m a a ω) ^ 2) P := by
    simpa only [Finset.sum_apply] using
      (memLp_finsetSum Finset.univ fun a _ => hm a a).integrable_sq
  change Integrable (fun ω => (p / 2) * (∑ a, (G ω *ᵥ e a) ⬝ᵥ (G ω *ᵥ e a)) -
      (p / 4) * (∑ a, ∑ b, (m a b ω + m b a ω) ^ 2) + (p ^ 2 / 2) * (∑ a, m a a ω) ^ 2) P ∧
    (∫ ω, (p / 2) * (∑ a, (G ω *ᵥ e a) ⬝ᵥ (G ω *ᵥ e a)) -
      (p / 4) * (∑ a, ∑ b, (m a b ω + m b a ω) ^ 2) + (p ^ 2 / 2) * (∑ a, m a a ω) ^ 2 ∂P) =
      s * chatAExpK d k p
  have hES : Integrable (fun ω => (p / 2) * (∑ a, (G ω *ᵥ e a) ⬝ᵥ (G ω *ᵥ e a)) -
      (p / 4) * (∑ a, ∑ b, (m a b ω + m b a ω) ^ 2)) P :=
    (hE.const_mul _).sub (hS.const_mul _)
  refine ⟨hES.add (hT.const_mul _), ?_⟩
  rw [integral_add hES (hT.const_mul _), integral_sub (hE.const_mul _) (hS.const_mul _)]
  simp_rw [integral_const_mul]
  rw [htr, integral_finsetSum _ fun a _ => (henergy a).1,
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI a b]
  have hsum (a : Fin k) := integral_finsetSum Finset.univ fun b _ => hI a b
  simp only [fun a => (henergy a).2, he, ite_true, mul_one, hsum, hsym]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, c, chatAExpK, aK, bK]
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hD₁ : (d : ℝ) - 1 ≠ 0 := (show 0 < (d : ℝ) - 1 by linarith).ne'
  have hD₂ : (d : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hD₁, hD₂]
  ring

end MatrixChaos.Lengths
