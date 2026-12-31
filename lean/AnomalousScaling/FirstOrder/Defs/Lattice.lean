module

public import AnomalousScaling.FirstOrder.Defs.Cells
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Lattice cubes, inner cubes and the good event

AZ §13.2 (`sections/13-first-order.tex:183-189`): the lattice cubes of a domain
`V = x_V + □_{m_V}` (which is `□_m` or `W_z`), their number, the `r`-inner cubes with the two
geometric facts of `13:185` and `13:187`, the good event of a family of fields and the sum `ς`
of the largest errors over the scales.

The threshold of the good event is a parameter `δ`; AZ takes `δ = ε̄/(2jh)` with `ε̄` of Lemma
`l.fo.propagation`.
-/

public section

open MeasureTheory Homogenization
open scoped Pointwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- `y + □_l` is a lattice cube of `V = x_V + □_{m_V}`: it lies in `V`, its scale is in
`[L', m_V]` and its centre in `3^{L'-2} ℤ^d` (`13:183`). -/
@[expose] def IsFoLatticeCube (L' : ℤ) (xV : Vec d) (mV : ℤ) (y : Vec d) (l : ℤ) : Prop :=
  L' ≤ l ∧ l ≤ mV ∧ (∃ w : Fin d → ℤ, y = latticePt (L' - 2) w) ∧ cube y l ⊆ cube xV mV

/-- `y + □_l` is `r`-inner: a lattice cube with `l ≤ m_V - 2` and
`|y - x_V|_∞ ≤ r 3^{m_V-2}` (`13:185`). -/
@[expose] def IsFoInner (r : ℕ) (L' : ℤ) (xV : Vec d) (mV : ℤ) (y : Vec d) (l : ℤ) : Prop :=
  IsFoLatticeCube L' xV mV y l ∧ l ≤ mV - 2 ∧ ‖y - xV‖ ≤ r * (3 : ℝ) ^ (mV - 2)

/-- **`13:183`**: there are finitely many lattice cubes, at most `3^{(d+1)(m_V-L'+2)}`; this is
`e^{Ch}` as `m_V - L' ≤ N_* h`. -/
theorem finite_ncard_foLatticeCube (L' : ℤ) (xV : Vec d) (mV : ℤ) :
    {q : Vec d × ℤ | IsFoLatticeCube L' xV mV q.1 q.2}.Finite ∧
      {q : Vec d × ℤ | IsFoLatticeCube L' xV mV q.1 q.2}.ncard ≤
        3 ^ ((d + 1) * (mV - L' + 2).toNat) := by
  set S := {q : Vec d × ℤ | IsFoLatticeCube L' xV mV q.1 q.2} with hS
  rcases S.eq_empty_or_nonempty with h | ⟨q₀, hq₀⟩
  · rw [h]
    simp
  have hL : L' ≤ mV := hq₀.1.trans hq₀.2.1
  set n := (mV - L' + 2).toNat with hn
  set h : ℝ := (3 : ℝ) ^ (L' - 2) with hh
  have h0 : 0 < h := zpow_pos three_pos _
  have hm : (3 : ℝ) ^ mV = h * ((3 ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, hh, ← zpow_natCast (3 : ℝ) n,
      ← zpow_add₀ (three_ne_zero' ℝ)]
    congr 1
    lia
  have hbox := fo_finite_ncard_intBox (fun i ↦ xV i / h - ((3 ^ n : ℕ) : ℝ) / 2) (3 ^ n)
  set W := {w : Fin d → ℤ | ∀ i, xV i / h - ((3 ^ n : ℕ) : ℝ) / 2 < w i ∧
    (w i : ℝ) < xV i / h - ((3 ^ n : ℕ) : ℝ) / 2 + ((3 ^ n : ℕ) : ℝ)} with hW
  set T := (fun p : (Fin d → ℤ) × ℤ ↦ (latticePt (L' - 2) p.1, p.2)) ''
    (W ×ˢ Set.Icc L' mV) with hT
  have hTfin : T.Finite := (hbox.1.prod (Set.finite_Icc _ _)).image _
  have hsub : S ⊆ T := by
    rintro ⟨y, l⟩ ⟨h1, h2, ⟨w, hw⟩, h4⟩
    dsimp only at h1 h2 hw h4
    refine ⟨(w, l), ⟨fun i ↦ ?_, h1, h2⟩, by rw [hw]⟩
    have hy : y ∈ cube y l := by
      rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
      exact div_pos (zpow_pos three_pos _) two_pos
    have hi := (norm_le_pi_norm (y - xV) i).trans_lt (mem_cube_iff_norm_sub_lt.1 (h4 hy))
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt, hw, hm] at hi
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, ← hh] at hi
    have e : xV i / h * h = xV i := div_mul_cancel₀ _ h0.ne'
    constructor
    · refine lt_of_mul_lt_mul_right ?_ h0.le
      linear_combination hi.1 + e
    · refine lt_of_mul_lt_mul_right ?_ h0.le
      linear_combination hi.2 - e
  refine ⟨hTfin.subset hsub, (Set.ncard_le_ncard hsub hTfin).trans ?_⟩
  refine (Set.ncard_image_le (hbox.1.prod (Set.finite_Icc _ _))).trans ?_
  rw [Set.ncard_prod, show (d + 1) * n = n * d + n by ring, pow_add, pow_mul]
  refine Nat.mul_le_mul hbox.2 ?_
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  have hlt : n < 3 ^ n := Nat.lt_pow_self (by norm_num)
  lia

/-- **`13:185`, `13:187`**: for `r ≤ 4`, a cube of scale in `[L', m_V - 2]` with a lattice
centre within `r 3^{m_V-2}` of `x_V` is contained in `V`, hence is `r`-inner. -/
theorem isFoInner_of {r : ℕ} (hr : r ≤ 4) {L' : ℤ} {xV y : Vec d} {mV l : ℤ} (hL : L' ≤ l)
    (hl : l ≤ mV - 2) (hlat : ∃ w : Fin d → ℤ, y = latticePt (L' - 2) w)
    (hy : ‖y - xV‖ ≤ r * (3 : ℝ) ^ (mV - 2)) : IsFoInner r L' xV mV y l := by
  refine ⟨⟨hL, by lia, hlat, foCube_subset_cube ?_⟩, hl, hy⟩
  have h1 : (3 : ℝ) ^ l ≤ (3 : ℝ) ^ (mV - 2) := zpow_le_zpow_right₀ (by norm_num) hl
  have h2 : (3 : ℝ) ^ mV = 9 * (3 : ℝ) ^ (mV - 2) := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (three_ne_zero' ℝ)]
    congr 1
    lia
  have h3 : (r : ℝ) * (3 : ℝ) ^ (mV - 2) ≤ 4 * (3 : ℝ) ^ (mV - 2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (zpow_nonneg zero_le_three _)
  linarith only [hy, h1, h2, h3]

/-- **`13:185`**: for `r ≤ 4`, the concentric cubes of an `r`-inner cube up to the scale
`m_V - 2` are `r`-inner (hence contained in `V`). -/
theorem IsFoInner.concentric {r : ℕ} (hr : r ≤ 4) {L' : ℤ} {xV y : Vec d} {mV l l' : ℤ}
    (h : IsFoInner r L' xV mV y l) (hll : l ≤ l') (hl' : l' ≤ mV - 2) :
    IsFoInner r L' xV mV y l' :=
  isFoInner_of hr (h.1.1.trans hll) hl' h.1.2.2.1 h.2.2

/-- **`13:187`**: let `U = y + □_t` be `r`-inner with `r ≤ 3`, let `k > L'`, and let the centre
of `V` lie in `3^{L'-2} ℤ^d`. Each cube in the definition of `B_φ(U)` is contained in an
`(r+1)`-inner cube whose scale is larger by at most one, or has scale at least `m_V - 5`; the
latter occurs only if `k ≥ m_V - 7`. -/
theorem foCubes_subset_inner {r : ℕ} (hr : r ≤ 3) {L' mV k t : ℤ} {xV y : Vec d}
    (hxV : ∃ w : Fin d → ℤ, xV = latticePt (L' - 2) w) (hU : IsFoInner r L' xV mV y t)
    (hk : L' < k) {q : Vec d × ℤ} (hq : q ∈ foCubes xV mV k y t) :
    (∃ (y' : Vec d) (l' : ℤ), IsFoInner (r + 1) L' xV mV y' l' ∧ l' ≤ q.2 + 1 ∧
        cube q.1 q.2 ⊆ cube y' l') ∨
      (mV - 5 ≤ q.2 ∧ mV - 7 ≤ k) := by
  have hsubV := foCubes_subset hq
  have hr4 : r + 1 ≤ 4 := by lia
  have hP : (0 : ℝ) < (3 : ℝ) ^ (mV - 2) := zpow_pos three_pos _
  have hcast : (r : ℝ) * (3 : ℝ) ^ (mV - 2) + (3 : ℝ) ^ (mV - 2) =
      ((r + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (mV - 2) := by
    push_cast
    ring
  have htP : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (mV - 2) := zpow_le_zpow_right₀ (by norm_num) hU.2.1
  rcases hq with ⟨h1, ⟨z, -, hz⟩, p, hpq, hpU⟩ | ⟨-, hUq, -, htq, hqk⟩
  · have hk2 : q.2 ≤ k + 2 := h1.le.trans (min_le_left _ _)
    rcases le_or_gt (mV - 5) q.2 with hbig | hsmall
    · exact Or.inr ⟨hbig, by lia⟩
    have hq2 : q.2 = k + 2 := by
      have h : q.2 = min (k + 2) mV := h1
      lia
    refine Or.inl ⟨q.1, q.2, ⟨⟨by lia, by lia, ?_, hsubV⟩, by lia, ?_⟩, by lia,
      Set.Subset.rfl⟩
    · obtain ⟨w, hw⟩ := hxV
      refine ⟨w + (3 : ℤ) ^ (q.2 - 1 - (L' - 2)).toNat • z, ?_⟩
      have h3 : (3 : ℝ) ^ (q.2 - 1) =
          (3 : ℝ) ^ (L' - 2) * (3 : ℝ) ^ (q.2 - 1 - (L' - 2)).toNat := by
        rw [← zpow_natCast (3 : ℝ) (q.2 - 1 - (L' - 2)).toNat, ← zpow_add₀ (three_ne_zero' ℝ)]
        congr 1
        lia
      rw [hz, hw]
      funext i
      simp only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h3]
      push_cast
      ring
    · obtain ⟨u, hu, v, hv, rfl⟩ := hpU
      have hv' : ‖v‖ < (3 : ℝ) ^ (k + 1) :=
        (pi_norm_lt_iff (zpow_pos three_pos _)).2 fun i ↦ by
          rw [Real.norm_eq_abs, abs_lt]
          exact hv i (Set.mem_univ i)
      have hu' := mem_cube_iff_norm_sub_lt.1 hu
      have hp' := mem_cube_iff_norm_sub_lt.1 hpq
      have hsplit : q.1 - xV = (y - xV) + ((u - y) + (v - (u + v - q.1))) := by abel
      have htri : ‖q.1 - xV‖ ≤ ‖y - xV‖ + (‖u - y‖ + (‖v‖ + ‖u + v - q.1‖)) := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add le_rfl
          ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))))
      have hk1 : (3 : ℝ) ^ q.2 = 3 * (3 : ℝ) ^ (k + 1) := by
        rw [hq2, mul_comm, ← zpow_add_one₀ (three_ne_zero' ℝ)]
        congr 1
        lia
      have hqP : (3 : ℝ) ^ q.2 * 3 ≤ (3 : ℝ) ^ (mV - 2) := by
        rw [← zpow_add_one₀ (three_ne_zero' ℝ)]
        exact zpow_le_zpow_right₀ (by norm_num) (by lia)
      linarith only [htri, hU.2.2, hu', hv', hp', htP, hk1, hqP, hcast, hP]
  · rcases le_or_gt q.2 (mV - 3) with hsmall | hbig
    · have hdist : ‖y - xV‖ ≤ ((r + 1 : ℕ) : ℝ) * (3 : ℝ) ^ (mV - 2) :=
        hU.2.2.trans (by linarith only [hcast, hP])
      have hLt := hU.1.1
      refine Or.inl ⟨y, q.2 + 1, isFoInner_of hr4 (by lia) (by lia) hU.1.2.2.1 hdist, le_rfl,
        foCube_subset_cube ?_⟩
      have hyq : y ∈ cube q.1 q.2 := hUq (by
        rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
        exact div_pos (zpow_pos three_pos _) two_pos)
      have h := mem_cube_iff_norm_sub_lt.1 hyq
      rw [norm_sub_rev] at h
      rw [zpow_add_one₀ (three_ne_zero' ℝ)]
      linarith only [h, zpow_pos (three_pos (α := ℝ)) q.2]
    · have hk2 : q.2 ≤ k + 2 := hqk.trans (min_le_left _ _)
      exact Or.inr ⟨by lia, by lia⟩

/-! ### The good event and the sum of the errors -/

variable [NeZero d] {ι : Type*}

/-- The good event of a family of fields `η_i`, on the domains `V_i = x_i + □_{m_i}`:
`ε(Q;η_i) ≤ δ` for every field and every lattice cube `Q` of its domain (`13:189`). The
errors are meaningful for fields which are uniformly elliptic on their domains. -/
@[expose] def IsFoGood (s σ : ℝ) (L' : ℤ) (δ : ℝ) (x : ι → Vec d) (mV : ι → ℤ)
    (η : ι → CoeffField d) : Prop :=
  ∀ (i : ι) (y : Vec d) (l : ℤ), IsFoLatticeCube L' (x i) (mV i) y l →
    foError (s / 8) σ y l (η i) ≤ δ

/-- The largest error `ε(Q;η_i)` of a lattice cube `Q` of scale `l` in a field of the
family; the supremum is over a finite set when `ι` is finite. -/
@[expose] noncomputable def foScaleMax (s σ : ℝ) (L' : ℤ) (x : ι → Vec d) (mV : ι → ℤ)
    (η : ι → CoeffField d) (l : ℤ) : ℝ :=
  ⨆ p : {p : ι × Vec d // IsFoLatticeCube L' (x p.1) (mV p.1) p.2 l},
    foError (s / 8) σ p.1.2 l (η p.1.1)

/-- `ς`, the sum over `l ∈ [L', m]` of the largest errors of the scale `l` (`13:189`). -/
@[expose] noncomputable def foSigma (s σ : ℝ) (L' m : ℤ) (x : ι → Vec d) (mV : ι → ℤ)
    (η : ι → CoeffField d) : ℝ :=
  ∑ l ∈ Finset.Icc L' m, foScaleMax s σ L' x mV η l

theorem le_foScaleMax [Finite ι] {s σ : ℝ} {L' : ℤ} {x : ι → Vec d} {mV : ι → ℤ}
    {η : ι → CoeffField d} {i : ι} {y : Vec d} {l : ℤ}
    (h : IsFoLatticeCube L' (x i) (mV i) y l) :
    foError (s / 8) σ y l (η i) ≤ foScaleMax s σ L' x mV η l := by
  have : Finite {p : ι × Vec d // IsFoLatticeCube L' (x p.1) (mV p.1) p.2 l} := by
    have hfin : {p : ι × Vec d | IsFoLatticeCube L' (x p.1) (mV p.1) p.2 l}.Finite := by
      refine (Set.finite_univ.prod (Set.finite_iUnion fun i ↦
        (finite_ncard_foLatticeCube L' (x i) (mV i)).1.image Prod.fst)).subset fun p hp ↦ ?_
      exact ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨p.1, (p.2, l), hp, rfl⟩⟩
    exact hfin.to_subtype
  exact le_ciSup (f := fun p : {p : ι × Vec d // IsFoLatticeCube L' (x p.1) (mV p.1) p.2 l} ↦
    foError (s / 8) σ p.1.2 l (η p.1.1)) (Set.finite_range _).bddAbove ⟨(i, y), h⟩

theorem foScaleMax_nonneg {s : ℝ} (hs : 0 < s) (σ : ℝ) (L' : ℤ) (x : ι → Vec d) (mV : ι → ℤ)
    (η : ι → CoeffField d) (l : ℤ) : 0 ≤ foScaleMax s σ L' x mV η l :=
  Real.iSup_nonneg fun _ ↦ foError_nonneg (by linarith only [hs]) ..

theorem foSigma_nonneg {s : ℝ} (hs : 0 < s) (σ : ℝ) (L' m : ℤ) (x : ι → Vec d) (mV : ι → ℤ)
    (η : ι → CoeffField d) : 0 ≤ foSigma s σ L' m x mV η :=
  Finset.sum_nonneg fun _ _ ↦ foScaleMax_nonneg hs ..

end AnomalousScaling.FirstOrder
