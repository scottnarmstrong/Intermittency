module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.Prelim.Perturb.CubeResponse
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Pullback.Response

/-!
# The error of a cube as a function of the field

The error `ε(U;η) = inf_H ℰ_t(U; η - H, σ)` of AZ §13 (`sections/13-first-order.tex:30-34`)
depends only on the field on `U`, and it is a measurable function of a random field with
symmetric part `ν I`: the shifted errors depend continuously on the antisymmetric matrix `H`,
so the infimum may be taken over a countable dense set of `H`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open scoped Matrix.Norms.Elementwise Topology

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

private theorem foShift_elliptic {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube x l) a) {H : Mat d} (hH : matTranspose H = -H) :
    IsUniformlyElliptic (cube x l) fun y ↦ a y + H := by
  have : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x l).ne
  exact ha.add_constant_skew hH

/-- Continuity of `ℰ_t` under a constant antisymmetric shift. -/
private theorem foHomogErrorS_sq_shift_le [NeZero d] {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (cube x l) a) {H : Mat d} (hH : matTranspose H = -H) {t σ : ℝ}
    (ht : 0 < t) (hσ : 0 < σ) :
    homogErrorS t 1 x l (fun y ↦ a y + H) σ ^ 2 ≤
      (1 + 2 * (σ⁻¹ * matrixOperatorNorm H)) *
        ((1 + σ⁻¹ * matrixOperatorNorm H) * homogErrorS t 1 x l a σ ^ 2 +
          σ⁻¹ * matrixOperatorNorm H) := by
  set δ := σ⁻¹ * matrixOperatorNorm H with hδ
  have hδ0 : 0 ≤ δ := mul_nonneg (inv_nonneg.2 hσ.le) (matrixOperatorNorm_nonneg H)
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have ha' : IsUniformlyElliptic (rotCube 1 x l) a := by rwa [compare_rotCube_one]
  have haH : IsUniformlyElliptic (rotCube 1 x l) fun y ↦ a y + H := by
    rw [compare_rotCube_one]
    exact foShift_elliptic ha hH
  set w : ℕ → ℝ := fun n ↦ (1 - (3 : ℝ) ^ (-(2 * t))) * (3 : ℝ) ^ (-(2 * t) * n) with hw
  have hr1 : (3 : ℝ) ^ (-(2 * t)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith only [ht])
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦
    mul_nonneg (sub_nonneg.2 hr1.le) (Real.rpow_nonneg zero_le_three _)
  have hwsum : HasSum w 1 := by
    have h := (hasSum_geometric_of_lt_one (Real.rpow_nonneg zero_le_three _) hr1).mul_left
      (1 - (3 : ℝ) ^ (-(2 * t)))
    rw [mul_inv_cancel₀ (sub_pos.2 hr1).ne'] at h
    exact h.congr_fun fun n ↦ by simp only [hw, Real.rpow_mul_natCast zero_le_three]
  set F : CoeffField d → ℕ → ℝ := fun b n ↦
    sSup ((fun Q ↦ coarseJ Q b σ) '' triadicSubcubes 1 x l (l - n)) with hF
  have hF0 : ∀ b n, 0 ≤ F b n := fun b n ↦
    Real.sSup_nonneg fun _ ⟨Q, _, h⟩ ↦ h ▸ coarseJ_nonneg Q b σ
  have hle : ∀ n : ℕ, F (fun y ↦ a y + H) n ≤ (1 + 2 * δ) * ((1 + δ) * F a n + δ) := by
    intro n
    have hk : l - (n : ℤ) ≤ l := by lia
    refine Real.sSup_le ?_ (mul_nonneg (by linarith only [hδ0])
      (add_nonneg (mul_nonneg (by linarith only [hδ0]) (hF0 a n)) hδ0))
    rintro _ ⟨Q, hQ, rfl⟩
    have hJF : coarseJ Q a σ ≤ F a n := by
      refine le_csSup (Set.Finite.bddAbove (Set.Finite.image _ ?_)) ⟨Q, hQ, rfl⟩
      refine ((finite_cellIndex d (l - n) l).image fun z ↦
        rotCube (1 : Mat d) (x + (3 : ℝ) ^ (l - (n : ℤ)) • fun i ↦ (z i : ℝ)) (l - n)).subset ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hQ
    set c := x + (3 : ℝ) ^ (l - (n : ℤ)) • fun i ↦ (z i : ℝ)
    have haQ : IsUniformlyElliptic (rotCube 1 c (l - n)) a :=
      compare_isUniformlyElliptic_mono ha' (perturb_subcube_subset 1 x hk hz)
    have h := coarseJ_sqrt_add_constant_skew h1 haQ hH hσ hσ
    rw [div_self (Real.sqrt_pos.2 hσ).ne', one_mul, div_self hσ.ne', sub_self, abs_zero,
      zero_add, ← hδ] at h
    set J := coarseJ (rotCube 1 c (l - n)) a σ with hJ
    have hJ0 : 0 ≤ J := coarseJ_nonneg ..
    have hroot : Real.sqrt (1 + J) ≤ 1 + Real.sqrt J := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt hJ0]
      linarith only [Real.sqrt_nonneg J]
    have h2 : Real.sqrt (coarseJ (rotCube 1 c (l - n)) (fun y ↦ a y + H) σ) ≤
        (1 + δ) * Real.sqrt J + δ :=
      h.trans (by linarith only [mul_le_mul_of_nonneg_left hroot hδ0])
    have h3 := (Real.sqrt_le_iff.1 h2).2
    refine h3.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hJF (by linarith only [hδ0])) δ)
      (by linarith only [hδ0])))
    have hs := Real.sq_sqrt hJ0
    have hamgm : 2 * Real.sqrt J ≤ J + 1 := by nlinarith only [sq_nonneg (Real.sqrt J - 1), hs]
    nlinarith only [hs, mul_le_mul_of_nonneg_left hamgm
      (mul_nonneg hδ0 (add_nonneg zero_le_one hδ0)),
      mul_nonneg (mul_nonneg hδ0 hδ0) hJ0, mul_nonneg hδ0 hJ0, hδ0, mul_nonneg hδ0 hδ0]
  have hA : HasSum (fun n ↦ w n * F a n) (homogErrorS t 1 x l a σ ^ 2) :=
    hasSum_homogErrorS_sq h1 ha' ht hσ
  have hB : HasSum (fun n ↦ w n * F (fun y ↦ a y + H) n)
      (homogErrorS t 1 x l (fun y ↦ a y + H) σ ^ 2) := hasSum_homogErrorS_sq h1 haH ht hσ
  have hC := ((hA.mul_left (1 + δ)).add (hwsum.mul_left δ)).mul_left (1 + 2 * δ)
  rw [mul_one] at hC
  refine hasSum_le (fun n ↦ ?_) hB hC
  exact (mul_le_mul_of_nonneg_left (hle n) (hw0 n)).trans_eq (by ring)

/-- `ε(U;η)` depends only on the values of the field on `U`. -/
theorem foError_congr_ae [NeZero d] {x : Vec d} {l : ℤ} {a b : CoeffField d}
    (ha : IsUniformlyElliptic (cube x l) a) (hab : a =ᵐ[volume.restrict (cube x l)] b) {t σ : ℝ}
    (ht : 0 < t) (hσ : 0 < σ) : foError t σ x l a = foError t σ x l b := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hb : IsUniformlyElliptic (cube x l) b := by
    refine ⟨fun i j ↦ (ha.1 i j).ae_eq (hab.mono fun y hy ↦ by rw [hy]), ?_⟩
    obtain ⟨lam, hlam, h⟩ := ha.2
    exact ⟨lam, hlam, by filter_upwards [h, hab] with y hy he using he ▸ hy⟩
  refine iInf_congr fun H ↦ ?_
  have hsq : ∀ c : CoeffField d, IsUniformlyElliptic (cube x l) c →
      HasSum (fun n : ℕ ↦ (1 - (3 : ℝ) ^ (-(2 * t))) * (3 : ℝ) ^ (-(2 * t) * n) *
        sSup ((fun Q ↦ coarseJ Q (fun y ↦ c y - H.1) σ) '' triadicSubcubes 1 x l (l - n)))
        (homogErrorS t 1 x l (fun y ↦ c y - H.1) σ ^ 2) := fun c hc ↦ by
    have hH : matTranspose (-H.1) = -(-H.1) :=
      (Matrix.transpose_neg H.1).trans (congrArg Neg.neg H.2)
    refine hasSum_homogErrorS_sq h1 ?_ ht hσ
    rw [compare_rotCube_one]
    simpa only [sub_eq_add_neg] using foShift_elliptic hc hH
  have himage : ∀ n : ℕ,
      (fun Q ↦ coarseJ Q (fun y ↦ a y - H.1) σ) '' triadicSubcubes 1 x l (l - n) =
        (fun Q ↦ coarseJ Q (fun y ↦ b y - H.1) σ) '' triadicSubcubes 1 x l (l - n) := by
    intro n
    refine Set.image_congr fun Q hQ ↦ coarseJ_congr_ae ?_ σ
    obtain ⟨z, hz, rfl⟩ := hQ
    have hsub := perturb_subcube_subset 1 x (show l - (n : ℤ) ≤ l by lia) hz
    rw [compare_rotCube_one x l] at hsub
    exact (ae_restrict_of_ae_restrict_of_subset hsub hab).mono fun y hy ↦
      congrArg (fun A : Mat d ↦ A - H.1) hy
  have heq := (hsq a ha).unique (by simpa only [himage] using hsq b hb)
  exact (sq_eq_sq₀ (homogErrorS_nonneg ht ..) (homogErrorS_nonneg ht ..)).1 heq

/-- **Measurability of `ε`** (`13:30-34`), for a random field with continuous entries and
symmetric part `ν I`. -/
theorem measurable_foError [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {ν : ℝ} (hν : 0 < ν)
    {A : Ω → CoeffField d} (hAc : ∀ ω i j, Continuous fun y ↦ A ω y i j)
    (hAs : ∀ ω y i j, A ω y i j + A ω y j i = 2 * ν * (1 : Mat d) i j)
    (hAm : ∀ y i j, Measurable fun ω ↦ A ω y i j) {x : Vec d} {l : ℤ}
    (ha : ∀ ω, IsUniformlyElliptic (cube x l) (A ω)) {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) :
    Measurable fun ω ↦ foError t σ x l (A ω) := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hneg : ∀ H : {H : Mat d // matTranspose H = -H}, matTranspose (-H.1) = -(-H.1) :=
    fun H ↦ (Matrix.transpose_neg H.1).trans (congrArg Neg.neg H.2)
  have : Nonempty {H : Mat d // matTranspose H = -H} :=
    ⟨⟨0, by rw [neg_zero]; exact Matrix.transpose_zero⟩⟩
  have : SecondCountableTopology (Mat d) := by
    change SecondCountableTopology (Fin d → Fin d → ℝ)
    infer_instance
  have : SecondCountableTopology {H : Mat d // matTranspose H = -H} :=
    TopologicalSpace.Subtype.secondCountableTopology _
  obtain ⟨D, hDc, hD⟩ :=
    TopologicalSpace.exists_countable_dense {H : Mat d // matTranspose H = -H}
  have : Countable D := hDc.to_subtype
  have : Nonempty D := hD.nonempty.to_subtype
  set f : {H : Mat d // matTranspose H = -H} → Ω → ℝ :=
    fun H ω ↦ homogErrorS t 1 x l (fun y ↦ A ω y - H.1) σ with hf
  have hfm : ∀ H, Measurable (f H) := by
    intro H
    refine measurable_homogErrorS_of hν h1 x l (A := fun ω y ↦ A ω y - H.1)
      (fun ω i j ↦ (hAc ω i j).sub continuous_const) (fun ω y i j ↦ ?_)
      (fun _ _ _ y _ i j ↦ (hAm y i j).sub measurable_const) (fun ω ↦ ?_) ht hσ
    · have h : H.1 j i = -H.1 i j := congrFun (congrFun H.2 i) j
      simp only [Matrix.sub_apply, h]
      linarith only [hAs ω y i j]
    · rw [compare_rotCube_one]
      simpa only [sub_eq_add_neg] using foShift_elliptic (ha ω) (hneg H)
  have key : ∀ ω, foError t σ x l (A ω) = ⨅ H : D, f H.1 ω := by
    intro ω
    have hbdd : BddBelow (Set.range fun H : D ↦ f H.1 ω) :=
      ⟨0, by rintro _ ⟨H, rfl⟩; exact homogErrorS_nonneg ht ..⟩
    refine le_antisymm (le_ciInf fun H ↦ foError_le ht σ x l (A ω) H.1.2)
      (le_foError fun H₀ hH₀ ↦ ?_)
    set K : {H : Mat d // matTranspose H = -H} := ⟨H₀, hH₀⟩ with hK
    change (⨅ H : D, f H.1 ω) ≤ f K ω
    set δ : {H : Mat d // matTranspose H = -H} → ℝ :=
      fun H ↦ σ⁻¹ * matrixOperatorNorm (K.1 - H.1) with hδ
    set g : {H : Mat d // matTranspose H = -H} → ℝ :=
      fun H ↦ (1 + 2 * δ H) * ((1 + δ H) * f K ω ^ 2 + δ H) with hg
    have hδc : Continuous δ :=
      continuous_const.mul (Continuous.comp (g := matrixOperatorNorm) (by
        unfold matrixOperatorNorm
        exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearMap))
        (continuous_const.sub continuous_subtype_val))
    have hgc : Continuous g := (continuous_const.add (continuous_const.mul hδc)).mul
      (((continuous_const.add hδc).mul continuous_const).add hδc)
    have hfg : ∀ H, f H ω ^ 2 ≤ g H := by
      intro H
      have hdiff : matTranspose (K.1 - H.1) = -(K.1 - H.1) := by
        change (K.1 - H.1).transpose = _
        rw [Matrix.transpose_sub, show K.1.transpose = -K.1 from K.2,
          show H.1.transpose = -H.1 from H.2]
        abel
      have haK : IsUniformlyElliptic (cube x l) fun y ↦ A ω y - K.1 := by
        simpa only [sub_eq_add_neg] using foShift_elliptic (ha ω) (hneg K)
      have h := foHomogErrorS_sq_shift_le haK hdiff ht hσ
      have he : (fun y ↦ A ω y - K.1 + (K.1 - H.1)) = fun y ↦ A ω y - H.1 :=
        funext fun y ↦ by abel
      rwa [he] at h
    have hgK : g K = f K ω ^ 2 := by
      have h0 : δ K = 0 := by
        have : matrixOperatorNorm (0 : Mat d) = 0 := by simp [matrixOperatorNorm]
        simp only [hδ, sub_self, this, mul_zero]
      simp only [hg, h0]
      ring
    have hmem : (⨅ H : D, f H.1 ω) ^ 2 ≤ g K := by
      have h0 : 0 ≤ ⨅ H : D, f H.1 ω := le_ciInf fun _ ↦ homogErrorS_nonneg ht ..
      have hcl : D ⊆ {H | (⨅ H : D, f H.1 ω) ^ 2 ≤ g H} := fun H hH ↦
        (pow_le_pow_left₀ h0 (ciInf_le hbdd ⟨H, hH⟩) 2).trans (hfg H)
      exact closure_minimal hcl (isClosed_le continuous_const hgc) (hD K)
    rw [hgK] at hmem
    exact le_of_pow_le_pow_left₀ two_ne_zero (homogErrorS_nonneg ht ..) hmem
  rw [funext key]
  exact Measurable.iInf fun H ↦ hfm H.1

end AnomalousScaling.FirstOrder
