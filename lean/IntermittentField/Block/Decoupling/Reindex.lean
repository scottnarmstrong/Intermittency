module

public import AnomalousScaling.Frozen.Defs.pairIndex
public import AnomalousScaling.Frozen.Defs.pairCells
public import AnomalousScaling.Frozen.Defs.subcubeIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
public import AnomalousScaling.Prelim.Pullback.Measurable
public import IntermittentField.Dissipation.Moments.Osc.Ancestors

/-! # Re-indexing pairs and cells between scales

Pairs and cells are indexed in units of `3^n`. A pair of cubes of the block is the same geometric
pair at every scale `s ≤ a`; its index at scale `s` is `3^(a-s)` times its index at scale `a`.
A cell of scale `s` in a pair at scale `a` is an ambient cell `x` of scale `a` and an offset `c`.
-/

public section

open Homogenization AnomalousScaling AnomalousScaling.Proof

namespace IntermittentField

variable {d : ℕ} {s a K l L' L m : ℤ}

/-- The cells of a cube of the lattice form a finite type. -/
noncomputable instance dcFintypeCellIndex (d : ℕ) (n k : ℤ) : Fintype (cellIndex d n k) :=
  @Fintype.ofFinite _ (finite_cellIndex d n k)

/-- The cells of a pair form a finite type. -/
noncomputable instance dcFintypePairCells (d : ℕ) (n L' : ℤ) (i : (Fin d → ℤ) × (Fin d → ℤ)) :
    Fintype (pairCells d n L' i) :=
  @Fintype.ofFinite _ (finite_pairCells (n := n) (L' := L') i)

/-- The index at scale `s` of the lattice point `3^a x`. -/
def dcScale (s a : ℤ) (x : Fin d → ℤ) : Fin d → ℤ := fun i ↦ (3 : ℤ) ^ (a - s).toNat * x i

theorem latticePt_dcScale (hsa : s ≤ a) (x : Fin d → ℤ) :
    latticePt s (dcScale s a x) = latticePt a x := osc_latticePt_scale hsa x

theorem latticePt_add (k : ℤ) (u v : Fin d → ℤ) :
    latticePt k (u + v) = latticePt k u + latticePt k v := by
  ext i
  simp only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, mul_add]

theorem dcScale_injective (s a : ℤ) : Function.Injective (dcScale (d := d) s a) := fun x y h ↦
  funext fun i ↦ mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (3 : ℤ) ≠ 0)) (congrFun h i)

theorem dcScale_sub (s a : ℤ) (x y : Fin d → ℤ) :
    dcScale s a (x - y) = dcScale s a x - dcScale s a y := funext fun _ ↦ mul_sub _ _ _

theorem dcScale_add (s a : ℤ) (x y : Fin d → ℤ) :
    dcScale s a (x + y) = dcScale s a x + dcScale s a y := funext fun _ ↦ mul_add _ _ _

private theorem dcScale_dvd_iff (hsa : s ≤ a) (haK : a ≤ K) (z : Fin d → ℤ) :
    (∀ i, (3 : ℤ) ^ (K - s).toNat ∣ dcScale s a z i) ↔ ∀ i, (3 : ℤ) ^ (K - a).toNat ∣ z i := by
  have h : (K - s).toNat = (a - s).toNat + (K - a).toNat := by omega
  simp only [dcScale, h, pow_add]
  exact forall_congr' fun i ↦ mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))

theorem dcScale_mem_subcube (hsa : s ≤ a) (haK : a ≤ K) (z : Fin d → ℤ) :
    dcScale s a z ∈ subcubeIndex d s K l ↔ z ∈ subcubeIndex d a K l := by
  refine and_congr (dcScale_dvd_iff hsa haK z) ?_
  change latticePt s (dcScale s a z) ∈ openCubeSet (originCube d l) ↔
    latticePt a z ∈ openCubeSet (originCube d l)
  rw [latticePt_dcScale hsa]

theorem exists_dcScale (hsa : s ≤ a) (haK : a ≤ K) {z' : Fin d → ℤ}
    (hz : z' ∈ subcubeIndex d s K l) : ∃ z ∈ subcubeIndex d a K l, dcScale s a z = z' := by
  have h : (K - s).toNat = (a - s).toNat + (K - a).toNat := by omega
  choose q hq using fun i ↦ (pow_dvd_pow (3 : ℤ) (by omega : (a - s).toNat ≤ (K - s).toNat)).trans
    (hz.1 i)
  refine ⟨q, (dcScale_mem_subcube hsa haK q).1 ?_, funext fun i ↦ (hq i).symm⟩
  have : dcScale s a q = z' := funext fun i ↦ (hq i).symm
  rwa [this]

/-- The geometric pairs of scale `a` are those of scale `s`, with indices multiplied by `3^(a-s)`. -/
@[expose] noncomputable def dcPairEquiv (hsa : s ≤ a) (ha : a + 2 ≤ L') (hL : L' ≤ L) :
    pairIndex d a L' L m ≃ pairIndex d s L' L m :=
  Equiv.ofBijective (fun i ↦ ⟨(dcScale s a i.1.1, dcScale s a i.1.2), by
    refine ⟨(dcScale_mem_subcube hsa (by omega) _).2 i.2.1, ?_⟩
    rw [← dcScale_sub]
    exact (dcScale_mem_subcube hsa (by omega) _).2 i.2.2⟩) (by
    constructor
    · intro i j h
      have h1 := congrArg (fun z ↦ z.1.1) h
      have h2 := congrArg (fun z ↦ z.1.2) h
      exact Subtype.ext (Prod.ext (dcScale_injective s a h1) (dcScale_injective s a h2))
    · intro ι
      obtain ⟨u, hu, hu'⟩ := exists_dcScale hsa (by omega) ι.2.1
      obtain ⟨v, hv, hv'⟩ := exists_dcScale hsa (by omega) ι.2.2
      refine ⟨⟨(u, u + v), hu, by simpa only [add_sub_cancel_left] using hv⟩,
        Subtype.ext (Prod.ext hu' ?_)⟩
      change dcScale s a (u + v) = ι.1.2
      rw [dcScale_add, hu', hv']
      abel)


/-- A cell of scale `s` in the pair `i` is an ambient cell `x` of the pair and an offset `c`. -/
@[expose] noncomputable def dcCellEquiv (hsa : s ≤ a) (ha : a + 2 ≤ L') (i : (Fin d → ℤ) × (Fin d → ℤ)) :
    pairCells d a L' i × cellIndex d s a ≃
      pairCells d s L' (dcScale s a i.1, dcScale s a i.2) :=
  (((pairCellOffsetEquiv i).prodCongr (Equiv.refl _)).trans
    ((((osc_coarseEquiv hsa).prodCongr (Equiv.refl _)).trans
      (blockCellEquiv hsa (by omega : a ≤ L' - 2))))).trans
    (pairCellOffsetEquiv (d := d) (n := s) (L' := L') (dcScale s a i.1, dcScale s a i.2)).symm

theorem dcCellEquiv_val (hsa : s ≤ a) (ha : a + 2 ≤ L') (i : (Fin d → ℤ) × (Fin d → ℤ))
    (xc : pairCells d a L' i × cellIndex d s a) :
    ((dcCellEquiv hsa ha i xc).1 : Fin d → ℤ) = dcScale s a xc.1.1 + xc.2.1 := by
  simp only [dcCellEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, pairCellOffsetEquiv,
    Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, blockCellEquiv_apply_val, Prod.map,
    osc_coarseEquiv_apply_val, Equiv.refl_apply]
  funext j
  simp only [Pi.add_apply, Pi.sub_apply, dcScale]
  ring

/-- The number of cells of scale `s` in a cell of scale `a`. -/
theorem nat_card_cellIndex (hsa : s ≤ a) :
    Nat.card (cellIndex d s a) = 3 ^ (d * (a - s).toNat) := by
  rw [Nat.card_coe_set_eq]
  exact TwoLevel.ncard_cellIndex_eq_pow hsa

end IntermittentField
