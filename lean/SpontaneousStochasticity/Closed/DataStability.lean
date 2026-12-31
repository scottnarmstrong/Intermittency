module

public import SpontaneousStochasticity.Closed.DiscountStability
public import SpontaneousStochasticity.Iterlip.Iterated
import Mathlib.Data.List.Forall2

/-!
# Uniform stability of finite killed iterates

Iterating the discount and load estimate controls all changes of the
data uniformly in viscosity on bounded sets of loads and positive discounts.
-/

public section

namespace SpontaneousStochasticity.Closed

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent Set
open ZeroTraceSobolev
open scoped ENNReal

private theorem closed_finiteIterate_memLp {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu : Ioi (0 : ℝ))
    (p : List (Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    MemLp (killedFiniteIterateL2 hg j z r nu p) ∞ (volume.restrict (openCube z r)) := by
  cases p with
  | nil =>
    let : IsFiniteMeasure (volume.restrict (openCube z r)) :=
      (killed_openCube_domain z r).isFiniteMeasure_restrict_volume
    exact (memLp_const 1).ae_eq (killedFiniteIterateL2_nil_ae hg j z r nu).symm
  | cons q qs =>
    exact (killedBoundedResolvent hg j z r nu q.1
      (killedIteratedLoad hg j z r nu q.2 qs)).2

private theorem closed_finiteIterate_cons {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu l : Ioi (0 : ℝ)) (f : KilledBoundedLoad (openCube z r))
    (qs : List (Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    killedFiniteIterateL2 hg j z r nu ((l, f) :: qs) =
      (killedBoundedResolvent hg j z r nu l (killedLoadProduct f
        ⟨killedFiniteIterateL2 hg j z r nu qs, closed_finiteIterate_memLp hg j z r nu qs⟩)).1 := by
  cases qs with
  | nil =>
    have he : killedLoadMultiplier f (killedFiniteIterateL2 hg j z r nu []) = f.1 := by
      apply Lp.ext
      filter_upwards [killedLoadMultiplier_ae f (killedFiniteIterateL2 hg j z r nu []),
        killedFiniteIterateL2_nil_ae hg j z r nu] with x hx h1
      simp only [hx, h1, mul_one]
    change toL2 (killedResolvent hg j z r nu.property l.property.le f.1) =
      toL2 (killedResolvent hg j z r nu.property l.property.le
        (killedLoadMultiplier f (killedFiniteIterateL2 hg j z r nu [])))
    rw [he]
  | cons _ _ => rfl

private theorem closed_boundedProduct_stability {d : ℕ} {Q : Set (Vec d)}
    (f f' u u' : KilledBoundedLoad Q) {D B E δ : ℝ}
    (hD : 0 ≤ D)
    (h : ∀ᵐ x ∂volume.restrict Q,
      |f.1 x| ≤ D ∧ |f'.1 x| ≤ D ∧ |u.1 x| ≤ B ∧ |u'.1 x| ≤ B ∧
        |u.1 x - u'.1 x| ≤ E ∧ |f.1 x - f'.1 x| ≤ δ) :
    ∀ᵐ x ∂volume.restrict Q,
      |(killedLoadProduct f u).1 x| ≤ D * B ∧
        |(killedLoadProduct f' u').1 x| ≤ D * B ∧
        |(killedLoadProduct f u).1 x - (killedLoadProduct f' u').1 x| ≤ D * E + δ * B := by
  filter_upwards [h, killedLoadMultiplier_ae f u.1, killedLoadMultiplier_ae f' u'.1] with x hx h₁ h₂
  change (killedLoadProduct f u).1 x = f.1 x * u.1 x at h₁
  change (killedLoadProduct f' u').1 x = f'.1 x * u'.1 x at h₂
  obtain ⟨hf, hf', hu, hu', hdiff, hff⟩ := hx
  rw [h₁, h₂]
  refine ⟨by rw [abs_mul]; exact mul_le_mul hf hu (abs_nonneg _) hD,
    by rw [abs_mul]; exact mul_le_mul hf' hu' (abs_nonneg _) hD, ?_⟩
  rw [show f.1 x * u.1 x - f'.1 x * u'.1 x =
    f.1 x * (u.1 x - u'.1 x) + (f.1 x - f'.1 x) * u'.1 x by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hf hdiff (abs_nonneg _) hD)
    (mul_le_mul hff hu' (abs_nonneg _) ((abs_nonneg _).trans hff))

/-- Uniform finite-iterate stability in essential supremum. The discounts
are at least b, the data have essential bound D, and the pairwise errors
in the loads and discounts are at most δ and η respectively. -/
theorem closedCube_finiteIterate_data_stability {d : ℕ} [NeZero d] {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (nu : Ioi (0 : ℝ)) {b D δ η : ℝ}
    (hb : 0 < b) (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (ps qs : List (Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r)))
    (h : List.Forall₂ (fun p q =>
      b ≤ (p.1 : ℝ) ∧ b ≤ (q.1 : ℝ) ∧ |(q.1 : ℝ) - p.1| ≤ η ∧
        ∀ᵐ x ∂volume.restrict (openCube z r),
          |p.2.1 x| ≤ D ∧ |q.2.1 x| ≤ D ∧ |p.2.1 x - q.2.1 x| ≤ δ) ps qs) :
    let U := killedFiniteIterateL2 hg j z r nu ps
    let V := killedFiniteIterateL2 hg j z r nu qs
    let K := max 1 (b⁻¹ * D)
    let E := b⁻¹ * δ + η * (b⁻¹ * (b⁻¹ * D))
    ∀ᵐ x ∂volume.restrict (openCube z r),
      |U x| ≤ K ^ ps.length ∧ |V x| ≤ K ^ ps.length ∧
        |U x - V x| ≤ (ps.length : ℝ) * K ^ ps.length * E := by
  intro U V K E
  let Q := openCube z r
  let μ := volume.restrict Q
  have hK : 1 ≤ K := le_max_left ..
  have hbD : b⁻¹ * D ≤ K := le_max_right ..
  have hE : 0 ≤ E := by dsimp [E]; positivity
  change ∀ᵐ x ∂μ, |killedFiniteIterateL2 hg j z r nu ps x| ≤ K ^ ps.length ∧
    |killedFiniteIterateL2 hg j z r nu qs x| ≤ K ^ ps.length ∧
    |killedFiniteIterateL2 hg j z r nu ps x - killedFiniteIterateL2 hg j z r nu qs x| ≤
      (ps.length : ℝ) * K ^ ps.length * E
  induction h with
  | nil =>
    filter_upwards [killedFiniteIterateL2_nil_ae hg j z r nu] with x h1
    simp only [h1, List.length_nil, pow_zero, abs_one, le_refl, sub_self, abs_zero,
      Nat.cast_zero, zero_mul, and_self]
  | @cons p q ps qs hp hh ih =>
    obtain ⟨hl, hl', hdiscount, hdata⟩ := hp
    let u : KilledBoundedLoad Q := ⟨killedFiniteIterateL2 hg j z r nu ps,
      closed_finiteIterate_memLp hg j z r nu ps⟩
    let v : KilledBoundedLoad Q := ⟨killedFiniteIterateL2 hg j z r nu qs,
      closed_finiteIterate_memLp hg j z r nu qs⟩
    let B := K ^ ps.length
    let e := (ps.length : ℝ) * B * E
    have hB : 0 ≤ B := pow_nonneg (zero_le_one.trans hK) _
    have he : 0 ≤ e := by dsimp [e]; positivity
    have hproducts := closed_boundedProduct_stability p.2 q.2 u v hD
      (D := D) (B := B) (E := e) (δ := δ) (by
        filter_upwards [ih, hdata] with x hx hx'
        exact ⟨hx'.1, hx'.2.1, hx.1, hx.2.1, hx.2.2, hx'.2.2⟩)
    let f := killedLoadProduct p.2 u
    let g := killedLoadProduct q.2 v
    have hf := closed_boundedResolvent_ae_abs_le hg j z r nu p.1 f
      (mul_nonneg hD hB) (hproducts.mono fun _ hx => hx.1)
    have hg' := closed_boundedResolvent_ae_abs_le hg j z r nu q.1 g
      (mul_nonneg hD hB) (hproducts.mono fun _ hx => hx.2.1)
    have hfg := closedCube_boundedResolvent_stability hg j z r nu p.1 q.1 f g
      (mul_nonneg hD hB) (add_nonneg (mul_nonneg hD he) (mul_nonneg hδ hB))
      (hproducts.mono fun _ hx => hx.2.1) (hproducts.mono fun _ hx => hx.2.2)
    have hpl := inv_anti₀ hb hl
    have hql := inv_anti₀ hb hl'
    have hp0 : 0 ≤ (p.1 : ℝ)⁻¹ := inv_nonneg.mpr p.1.property.le
    have hq0 : 0 ≤ (q.1 : ℝ)⁻¹ := inv_nonneg.mpr q.1.property.le
    have hstep (l : Ioi (0 : ℝ)) (hl : (l : ℝ)⁻¹ ≤ b⁻¹) :
        (l : ℝ)⁻¹ * (D * B) ≤ K * B := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hl hD).trans hbD) hB
    have herror :
        (p.1 : ℝ)⁻¹ * (D * e + δ * B) +
          |(q.1 : ℝ) - p.1| * ((p.1 : ℝ)⁻¹ * ((q.1 : ℝ)⁻¹ * (D * B))) ≤
        ((ps.length : ℝ) + 1) * (K * B) * E := by
      calc
        _ ≤ b⁻¹ * (D * e + δ * B) + η * (b⁻¹ * (b⁻¹ * (D * B))) := by gcongr
        _ = (b⁻¹ * D) * e + B * E := by dsimp [E]; ring
        _ ≤ K * e + B * E := add_le_add (mul_le_mul_of_nonneg_right hbD he) le_rfl
        _ ≤ K * e + (K * B) * E := by
          apply add_le_add le_rfl
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB hK) hE
        _ = _ := by dsimp [e]; ring
    rw [closed_finiteIterate_cons hg j z r nu p.1 p.2 ps,
      closed_finiteIterate_cons hg j z r nu q.1 q.2 qs]
    filter_upwards [hf, hg', hfg] with x hx hx' hdiff
    simp only [List.length_cons, pow_succ', Nat.cast_add, Nat.cast_one]
    exact ⟨hx.trans (hstep p.1 hpl), hx'.trans (hstep q.1 hql), hdiff.trans herror⟩

end SpontaneousStochasticity.Closed
