module

public import IntermittentField.Inviscid.Balance.Event.Duality

/-!
# The pairing of `H^{-s}` against `H^{s}` along a sequence (Lemma 7.3)

`sections/07-inviscid.tex:190-194`. A function with a Bessel-potential bound is square integrable
(`ivflux_memLp`); `ivflux_tendsto_pairing`: if `g_n` has summable increments in `H^{-s}` and `f ∈ H^{s}`, then
`∫ g_n f` converges. This is the existence half of the flux (e.inv.flux).
-/

public section

open MeasureTheory Homogenization SpontaneousStochasticity Filter Topology

namespace IntermittentField

variable {d : ℕ}

/-- A function with a finite Bessel-potential bound lies in `L²`. -/
theorem ivflux_memLp {s C : ℝ} {f : Vec d → ℝ} (h : HasSobolevNormLE s f C) : MemLp f 2 volume := by
  obtain ⟨u, v, hu, -, -⟩ := h
  have h1 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ f (WithLp.ofLp x)) 2 volume := by
    refine ((Lp.memLp u).re).ae_eq ?_
    filter_upwards [hu] with x hx
    simp [hx]
  exact h1.comp_measurePreserving (PiLp.volume_preserving_toLp (Fin d))

/-- `HasSobolevNormLE` depends on the function only up to null sets. -/
theorem ivflux_hasSobolevNormLE_congr {s C : ℝ} {f g : Vec d → ℝ} (h : HasSobolevNormLE s f C)
    (hfg : f =ᵐ[volume] g) : HasSobolevNormLE s g C := by
  obtain ⟨u, v, hu, hv, hn⟩ := h
  have := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp hfg
  refine ⟨u, v, ?_, hv, hn⟩
  filter_upwards [hu, this] with x hx hxe
  exact hx.trans (congrArg Complex.ofReal hxe)

/-- The bound of a `HasSobolevNormLE` is nonnegative. -/
theorem ivflux_bound_nonneg {s C : ℝ} {f : Vec d → ℝ} (h : HasSobolevNormLE s f C) : 0 ≤ C :=
  let ⟨_, _, _, _, hn⟩ := h
  (norm_nonneg _).trans hn

/-- If `g_n ∈ H^{-s}` are uniformly bounded with summable increments in `H^{-s}`, then `∫ g_n f`
converges for every `f ∈ H^{s}`. -/
theorem ivflux_tendsto_pairing {s A B : ℝ} {g : ℕ → Vec d → ℝ} {f : Vec d → ℝ} {t : ℕ → ℝ}
    (hf : HasSobolevNormLE s f B) (hA : ∀ n, HasSobolevNormLE (-s) (g n) A)
    (hd : ∀ n, HasSobolevNormLE (-s) (fun x ↦ g n x - g (n + 1) x) (t n)) (ht : Summable t) :
    ∃ L : ℝ, Tendsto (fun n ↦ ∫ x, g n x * f x) atTop (𝓝 L) := by
  have hB := ivflux_bound_nonneg hf
  have hint n : Integrable (fun x ↦ g n x * f x) volume :=
    (ivflux_memLp (hA n)).integrable_mul (ivflux_memLp hf)
  have hdist n : dist (∫ x, g n x * f x) (∫ x, g (n + 1) x * f x) ≤ t n * B := by
    rw [Real.dist_eq, ← integral_sub (hint n) (hint (n + 1))]
    have := ivbal_dual_le (hd n) hf
    simpa [sub_mul] using this
  have hs : CauchySeq fun n ↦ ∫ x, g n x * f x :=
    cauchySeq_of_summable_dist ((ht.mul_right B).of_nonneg_of_le (fun _ ↦ dist_nonneg) hdist)
  exact cauchySeq_tendsto_of_complete hs

/-- A property of slopes closed under linear combinations and true for the coordinate vectors holds for all
slopes. -/
theorem ivbal_basis_induction [NeZero d] {P : Vec d → Prop}
    (hc : ∀ (c c' : ℝ) (ξ η : Vec d), P ξ → P η → P (c • ξ + c' • η))
    (hb : ∀ a : Fin d, P (Pi.single a 1)) (ξ : Vec d) : P ξ := by
  have h0 : P 0 := by
    simpa using hc 0 0 _ _ (hb ⟨0, Nat.pos_of_neZero d⟩) (hb ⟨0, Nat.pos_of_neZero d⟩)
  have hsum : P (∑ a, ξ a • (Pi.single a 1 : Vec d)) :=
    Finset.sum_induction _ P (fun x y hx hy ↦ by simpa using hc 1 1 _ _ hx hy) h0
      fun a _ ↦ by simpa using hc (ξ a) 0 _ _ (hb a) (hb a)
  have hξ : (∑ a, ξ a • (Pi.single a 1 : Vec d)) = ξ := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rwa [hξ] at hsum

end IntermittentField
