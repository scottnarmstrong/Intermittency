module

public import AZCondensed.Model.Meas.Harmonic
public import AZCondensed.Frozen.Defs.homogenizationAtom
public import Algsuperdiff.Section3.Observable.Comparator
import AZCondensed.Prelim.Dirichlet.AtomResponse
import Homogenization.Book.Ch02.Theorems.DeterministicIdentities
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The harmonic variational formula for the atom with countable competitors. -/

public section

open MeasureTheory hiding average
open Homogenization Homogenization.Book.Ch02 Filter TopologicalSpace
open Algsuperdiff.Section3.Observable Algsuperdiff.Section4.Provider.Annular
open scoped ENNReal Topology Matrix.Norms.Elementwise RealInnerProductSpace

namespace AZCondensed.Model

noncomputable section

variable {d : ℕ}

/-- Extract a matrix row in the Euclidean vector carrier. -/
@[expose] def atomRowToHilbert (i : Fin d) : Mat d →L[ℝ] HilbertVec d :=
  (HilbertVec.continuousLinearEquivVec d).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Vec d) i)

/-- Normalized gradient energy in the variational atom. -/
@[expose] def atomEnergy (D : Domain d) (G : HilbertVectorL2 (D : Set (Vec d))) : ℝ :=
  (volume (D : Set (Vec d))).toReal⁻¹ * ‖G‖ ^ 2

/-- Average flux discrepancy in the variational atom. -/
@[expose] def atomFlux (D : Domain d) (σ : ℝ)
    (a : Lp (Mat d) 2 (volumeMeasureOn (D : Set (Vec d))))
    (G : HilbertVectorL2 (D : Set (Vec d))) : Vec d :=
  fun i ↦ (volume (D : Set (Vec d))).toReal⁻¹ * inner ℝ
    ((atomRowToHilbert i).compLpL 2 _ (a - Lp.const 2 _ (σ • (1 : Mat d)))) G

private theorem atomEnergy_h1 (D : Domain d) (u : H1Function (D : Set (Vec d))) :
    atomEnergy D u.gradToHilbertVectorL2 = average D (fun x ↦ vecNormSq (u.grad x)) := by
  unfold atomEnergy average
  congr 1
  rw [← real_inner_self_eq_norm_sq]
  exact inner_toHilbertVectorL2OfVecField_eq_integral u.grad_memVectorL2 u.grad_memVectorL2

private theorem atomFlux_h1 (D : Domain d) (σ : PositiveScalar)
    (a : Lp (Mat d) 2 (volumeMeasureOn (D : Set (Vec d)))) (u : H1Function (D : Set (Vec d))) :
    atomFlux D σ.val a u.gradToHilbertVectorL2 = averageVec D
      (fun x ↦ matVecMul (a x - isotropicComparatorMatrix σ) (u.grad x)) := by
  funext i
  unfold atomFlux averageVec average
  congr 1
  let μ := volumeMeasureOn (D : Set (Vec d))
  let C := Lp.const 2 μ (σ.val • (1 : Mat d))
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(atomRowToHilbert i).coeFn_compLpL (a - C), Lp.coeFn_sub a C,
    Lp.coeFn_const (p := 2) (μ := μ) (σ.val • (1 : Mat d)),
    u.coeFn_gradToHilbertVectorL2] with x hx hsub hc hu
  rw [hx, hsub, Pi.sub_apply, hc, hu, HilbertVec.inner_def, HilbertVec.toVec_ofVec]
  rfl

/-- The averaged flux discrepancy is continuous in the two L² arguments. -/
theorem continuous_atomFlux (D : Domain d) (σ : ℝ) :
    Continuous (fun p : Lp (Mat d) 2 (volumeMeasureOn (D : Set (Vec d))) ×
      HilbertVectorL2 (D : Set (Vec d)) ↦ atomFlux D σ p.1 p.2) := by
  let U := (D : Set (Vec d))
  let μ := volumeMeasureOn U
  let L := Lp (Mat d) 2 μ
  let H := HilbertVectorL2 U
  let c : L := Lp.const 2 μ (σ • (1 : Mat d))
  apply continuous_pi
  intro i
  let R : L →L[ℝ] H := (atomRowToHilbert i).compLpL 2 μ
  have hc : Continuous (fun p : L × H ↦ p.1 - c) := continuous_fst.sub continuous_const
  have hR : Continuous (fun p : L × H ↦ R (p.1 - c)) := R.continuous.comp hc
  have hv : Continuous (fun p : L × H ↦ inner ℝ (R (p.1 - c)) p.2) := hR.inner continuous_snd
  exact continuous_const.mul hv

private theorem atomRatio_nonneg (D : Domain d) (σ : ℝ)
    (a : Lp (Mat d) 2 (volumeMeasureOn (D : Set (Vec d))))
    (G : HilbertVectorL2 (D : Set (Vec d))) :
    0 ≤ vecNormSq (atomFlux D σ a G) / atomEnergy D G := by
  exact div_nonneg (vecNormSq_nonneg _) (by unfold atomEnergy; positivity)

private theorem continuousAt_atomRatio (D : Domain d) (σ : ℝ)
    (a : Lp (Mat d) 2 (volumeMeasureOn (D : Set (Vec d))))
    (G : HilbertVectorL2 (D : Set (Vec d))) (hG : atomEnergy D G ≠ 0) :
    ContinuousAt (fun p : Lp (Mat d) 2 (volumeMeasureOn (D : Set (Vec d))) ×
      HilbertVectorL2 (D : Set (Vec d)) ↦
      vecNormSq (atomFlux D σ p.1 p.2) / atomEnergy D p.2) (a, G) := by
  have hn : Continuous (vecNormSq (d := d)) := by
    unfold vecNormSq vecDot
    fun_prop
  exact (hn.comp (continuous_atomFlux D σ)).continuousAt.div
    (by unfold atomEnergy; fun_prop) hG

private theorem scalarResponseSet_compact (D : Domain d) (a : CoeffOn D) (σ : PositiveScalar) :
    IsCompact (scalarResponseSet a σ) := by
  let f := fun e : Vec d ↦ responseJ D a (inverseSqrtLoad σ e) (sqrtLoad σ e)
  have hc : Continuous f := by
    dsimp only [f]
    simp_rw [responseJ_eq_coarseMatrices_formula_canonical]
    unfold inverseSqrtLoad sqrtLoad vecDot matVecMul
    fun_prop
  have hclosed : IsClosed {e : Vec d | vecNorm e = 1} := by
    apply isClosed_eq _ continuous_const
    have hc' : Continuous (vecNormSq (d := d)) := by
      unfold vecNormSq vecDot
      fun_prop
    have h : (fun e : Vec d ↦ Real.sqrt (vecNormSq e)) = vecNorm := by
      funext e
      rw [← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]
    rw [← h]
    exact Real.continuous_sqrt.comp hc'
  have hb : Bornology.IsBounded {e : Vec d | vecNorm e = 1} := by
    apply (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := 1)).subset
    intro e he
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h := PiLp.norm_apply_le (WithLp.toLp 2 e : EuclideanSpace ℝ (Fin d)) i
    exact h.trans_eq he
  have hs : IsCompact {e : Vec d | vecNorm e = 1} :=
    Metric.isCompact_of_isClosed_isBounded hclosed hb
  have he : f '' {e : Vec d | vecNorm e = 1} = scalarResponseSet a σ := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, scalarResponseSet, f, eq_comm]
  rw [← he]
  exact hs.image hc

private theorem homogenizationAtom_eq_scalarMax [NeZero d] (D : Domain d) (a : CoeffOn D)
    (σ : PositiveScalar) :
    homogenizationAtom D a.toCoeffField σ.val = max (scalarResponseMax a σ) (scalarResponseMax a.transpose σ) := by
  have he (e : Vec d) : vecNormSq e = 1 ↔ vecNorm e = 1 := by
    rw [← vecNorm_sq_eq_vecNormSq, pow_eq_one_iff_of_nonneg (vecNorm_nonneg _) two_ne_zero]
  have hset : {r | ∃ b : CoeffField d, (b = a.toCoeffField ∨ b = fun x ↦ matTranspose (a x)) ∧
      ∃ e : Vec d, vecNormSq e = 1 ∧
        r = ResponseJ (D : Set (Vec d)) ((Real.sqrt σ.val)⁻¹ • e) (Real.sqrt σ.val • e) b} =
      scalarResponseSet a σ ∪ scalarResponseSet a.transpose σ := by
    ext r
    constructor
    · rintro ⟨b, hb, e, hn, rfl⟩
      rcases hb with rfl | rfl
      · exact Or.inl ⟨e, (he e).1 hn, (Internal.Ch02.book_responseJ_eq_ResponseJ D a _ _).symm⟩
      · exact Or.inr ⟨e, (he e).1 hn, (Internal.Ch02.book_responseJ_eq_ResponseJ D a.transpose _ _).symm⟩
    · rintro (⟨e, hn, rfl⟩ | ⟨e, hn, rfl⟩)
      · exact ⟨_, Or.inl rfl, e, (he e).2 hn, Internal.Ch02.book_responseJ_eq_ResponseJ D a _ _⟩
      · exact ⟨_, Or.inr rfl, e, (he e).2 hn, Internal.Ch02.book_responseJ_eq_ResponseJ D a.transpose _ _⟩
  have hn (b : CoeffOn D) : (scalarResponseSet b σ).Nonempty := by
    let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    exact ⟨_, basisVec i, (he _).1 (vecNormSq_basisVec i), rfl⟩
  unfold homogenizationAtom scalarResponseMax
  rw [hset, csSup_union (scalarResponseSet_compact D a σ).bddAbove (hn a)
    (scalarResponseSet_compact D a.transpose σ).bddAbove (hn a.transpose)]

private theorem continuous_harmonicExtensionGradient [NeZero d] (D : Domain d)
    {j : ℝ} (hj : 1 ≤ j) (a : Lp (Mat d) 2 (volumeMeasureOn (D : Set (Vec d))))
    (ha : IsUniformlyElliptic (D : Set (Vec d)) a) (hstr : a ∈ dirichletStratum D j) :
    let U := (D : Set (Vec d))
    let hU : IsOpen U ∧ Bornology.IsBounded U := ⟨D.isOpen, D.isBoundedDomain.isBounded⟩
    Continuous (fun p : h1GraphClosedSubmodule (U := U) ↦
      (harmonicExtensionGraph hU a ha p).val.2) := by
  intro U hU
  let H := h1GraphClosedSubmodule (U := U)
  let A := {c : Lp (Mat d) 2 (volume.restrict U) // IsUniformlyElliptic U c}
  let S : Set (A × H) := {p | p.1.val ∈ dirichletStratum U j}
  let E (p : A × H) := harmonicExtensionGraph hU p.1.val p.1.property p.2
  have hE : ContinuousOn E S := continuousOn_harmonicExtensionGraph D hj
  let f (p : H) : A × H := (⟨a, ha⟩, p)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  have hmap (p : H) : f p ∈ S := hstr
  have hc : Continuous (E ∘ f) := hE.comp_continuous hf hmap
  have hp : Continuous (fun p : H ↦ p.val.2) := continuous_snd.comp continuous_subtype_val
  exact hp.comp hc

/-- Lemma 3.4 (harmonic dense). The harmonic boundary correction on a fixed coefficient stratum
gives the countable formula for the atom using any dense sequence of H¹ data. A zero gradient
contributes zero to the supremum. -/
theorem homogenizationAtom_eq_iSup_harmonicExtension [NeZero d]
    (D : Domain d) (b : CoeffOn D) (σ : PositiveScalar) {ν : ℝ} (hν : 0 < ν)
    (hs : ∀ᵐ x ∂volumeMeasureOn (D : Set (Vec d)), symmPart (b x) = scalarMatrix ν)
    (a : Bool → Lp (Mat d) 2 (volumeMeasureOn (D : Set (Vec d))))
    (ha : ∀ t, IsUniformlyElliptic (D : Set (Vec d)) (a t))
    (ha₀ : (a false : CoeffField d) =ᵐ[volumeMeasureOn (D : Set (Vec d))] b.toCoeffField)
    (ha₁ : (a true : CoeffField d) =ᵐ[volumeMeasureOn (D : Set (Vec d))] b.transpose.toCoeffField)
    (j : ℝ) (hj : 1 ≤ j) (hstr : ∀ t, a t ∈ dirichletStratum D j)
    (f : ℕ → h1GraphClosedSubmodule (U := (D : Set (Vec d)))) (hf : DenseRange f) :
    let U := (D : Set (Vec d))
    let hU : IsOpen U ∧ Bornology.IsBounded U := ⟨D.isOpen, D.isBoundedDomain.isBounded⟩
    let G (t : Bool) (n : ℕ) :=
      (harmonicExtensionGraph hU (a t) (ha t) (f n)).val.2
    homogenizationAtom U b.toCoeffField σ.val = (2 * σ.val * ν)⁻¹ *
      ⨆ t : Bool, ⨆ n : ℕ, vecNormSq (atomFlux D σ.val (a t) (G t n)) / atomEnergy D (G t n) := by
  intro U hU G
  let B (t : Bool) : CoeffOn D := if t then b.transpose else b
  have hB (t : Bool) : (a t : CoeffField d) =ᵐ[volumeMeasureOn U] (B t).toCoeffField := by
    cases t
    · exact ha₀
    · exact ha₁
  have hm (t : Bool) : B t = b ∨ B t = b.transpose := by cases t <;> simp [B]
  let V : Set ℝ := {r | ∃ c : CoeffOn D, (c = b ∨ c = b.transpose) ∧
    ∃ v : Solution D c, 0 < average D (fun x ↦ vecNormSq (v.toH1.grad x)) ∧
      r = vecNormSq (averageVec D (fun x ↦
        matVecMul (c x - isotropicComparatorMatrix σ) (v.toH1.grad x))) /
          average D (fun x ↦ vecNormSq (v.toH1.grad x))}
  obtain ⟨hMax, hbound, hratio⟩ := Prelim.atom_response_variational_identity D b σ hν hs
  change BddAbove V at hbound
  rw [homogenizationAtom_eq_scalarMax, ← hMax, hratio]
  congr 1
  let F (t : Bool) (p : h1GraphClosedSubmodule (U := U)) :=
    (harmonicExtensionGraph hU (a t) (ha t) p).val.2
  let K (t : Bool) (p : h1GraphClosedSubmodule (U := U)) :=
    vecNormSq (atomFlux D σ.val (a t) (F t p)) / atomEnergy D (F t p)
  have hcontinuous (t : Bool) : Continuous (F t) :=
    continuous_harmonicExtensionGradient D hj (a t) (ha t) (hstr t)
  have hflux (t : Bool) (v : H1Function U) :
      atomFlux D σ.val (a t) v.gradToHilbertVectorL2 =
        averageVec D (fun x ↦ matVecMul (B t x - isotropicComparatorMatrix σ) (v.grad x)) := by
    rw [atomFlux_h1 D σ]
    funext i
    unfold averageVec average
    congr 1
    exact integral_congr_ae ((hB t).mono fun x hx ↦ by simp only [hx])
  have hs₀ : 0 ≤ sSup V := by
    apply Real.sSup_nonneg
    rintro r ⟨c, _, v, hv, rfl⟩
    exact div_nonneg (vecNormSq_nonneg _) hv.le
  have hle (t : Bool) (p : h1GraphClosedSubmodule (U := U)) : K t p ≤ sSup V := by
    obtain ⟨u, _, _, hu⟩ := harmonicExtensionGraph_realization D.isDomain (a t) (ha t) p
    have huv : u.toH1.gradToHilbertVectorL2 = F t p := congrArg Prod.snd hu
    by_cases h : atomEnergy D (F t p) = 0
    · simpa only [K, h, div_zero] using hs₀
    · have hpos : 0 < atomEnergy D (F t p) := lt_of_le_of_ne (by unfold atomEnergy; positivity) (Ne.symm h)
      let v : Solution D (B t) := ⟨u.toH1, u.isHarmonic.of_ae_eq_coeff (hB t)⟩
      refine le_csSup hbound ⟨B t, hm t, v, ?_, ?_⟩
      · rw [← atomEnergy_h1 D u.toH1, huv]
        exact hpos
      · dsimp only [K, v]
        rw [← huv, hflux, atomEnergy_h1]
  have hsup (t : Bool) : BddAbove (Set.range fun n ↦ K t (f n)) :=
    ⟨_, by rintro r ⟨n, rfl⟩; exact hle t (f n)⟩
  have hsup' : BddAbove (Set.range fun t ↦ ⨆ n : ℕ, K t (f n)) :=
    ⟨_, by rintro r ⟨t, rfl⟩; exact ciSup_le (fun n ↦ hle t (f n))⟩
  change sSup V = ⨆ t : Bool, ⨆ n : ℕ, K t (f n)
  apply le_antisymm _ (ciSup_le fun t ↦ ciSup_le fun n ↦ hle t (f n))
  refine Real.sSup_le ?_ ((atomRatio_nonneg D σ.val (a false) (F false (f 0))).trans
    ((le_ciSup (hsup false) 0).trans (le_ciSup hsup' false)))
  rintro r ⟨c, hc, v, hv, rfl⟩
  obtain ⟨t, rfl⟩ : ∃ t, B t = c := by
    rcases hc with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  let p : h1GraphClosedSubmodule (U := U) := ⟨_, h1_pair_mem_h1GraphClosedSubmodule v.toH1⟩
  let u : AHarmonicFunction (a t) U := ⟨v.toH1, v.isHarmonic.of_ae_eq_coeff (hB t).symm⟩
  have hp : F t p = v.toH1.gradToHilbertVectorL2 := by
    exact congrArg (fun q : h1GraphClosedSubmodule (U := U) ↦ q.val.2)
      (harmonicExtensionGraph_fixed D.isDomain (ha t) u)
  have he : atomEnergy D (F t p) ≠ 0 := by
    rw [hp, atomEnergy_h1]
    exact hv.ne'
  have hconst : ContinuousAt (fun _ : h1GraphClosedSubmodule (U := U) ↦ a t) p :=
    continuousAt_const
  have hcont : ContinuousAt (K t) p :=
    (continuousAt_atomRatio D σ.val (a t) (F t p) he).comp₂ hconst (hcontinuous t).continuousAt
  obtain ⟨s, hsrange, hslim⟩ := mem_closure_iff_seq_limit.mp (hf p)
  have hk : K t p ≤ ⨆ n, K t (f n) :=
    le_of_tendsto' (hcont.tendsto.comp hslim) fun n ↦ by
      obtain ⟨i, hi⟩ := hsrange n
      change K t (s n) ≤ _
      rw [← hi]
      exact le_ciSup (hsup t) i
  calc
    _ = K t p := by
      dsimp only [K]
      rw [hp, hflux, atomEnergy_h1]
    _ ≤ _ := hk.trans (le_ciSup hsup' t)

end
end AZCondensed.Model
