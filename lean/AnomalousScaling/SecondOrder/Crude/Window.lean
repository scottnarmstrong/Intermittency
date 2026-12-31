module

public import AnomalousScaling.SecondOrder.Crude.Chain
public import AnomalousScaling.TwoLevel.Defs.Admissible
public import AnomalousScaling.TwoLevel.Defs.Solutions
public import AnomalousScaling.TwoLevel.Defs.LinearSlope
public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Frozen.eq_cellMatrix_iff
import AnomalousScaling.Prelim.RegAB.Size
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.LocalStability.Pairings.Equations
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.TwoLevel.C.Pointwise
import AnomalousScaling.Weighted.Defs.Homogeneity

/-!
# The two-level pair of a window of the chain

At the scales `(L', L, m) = (L_{s-2}, L_{s-1}, L_s)` the pair `(w[ξ], g[ξ])` of Definition
d.two.level has a representative on the child which is linear in `ξ`, is admissible, has the size
of (t.two.level (a)), and has the transposed cell averages `r_{s,y}` of the chain
(`sections/11-second-order.tex:160-168`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

variable {d : ℕ}

private theorem so_normalizedSize_congr (σ : ℤ → ℝ) (Cδ : ℝ) (l : ℤ) (U : Set (Vec d))
    {u v : Vec d → ℝ} (h : u =ᵐ[volume.restrict U] v) (g : Vec d → Vec d) :
    normalizedSize σ Cδ l U u g = normalizedSize σ Cδ l U v g := by
  have ha : volumeAverage U u = volumeAverage U v := by
    unfold volumeAverage
    rw [integral_congr_ae h]
  have hosc : cubeOscillation U l u = cubeOscillation U l v := by
    unfold cubeOscillation Algsuperdiff.Section4.Support.normalizedL2On volumeAverage
    unfold volumeAverage at ha
    rw [ha]
    refine congrArg (fun t : ℝ ↦ (3 : ℝ) ^ (-l) * Real.sqrt ((volume U).toReal⁻¹ * t))
      (integral_congr_ae ?_)
    filter_upwards [h] with x hx
    rw [hx]
  rw [normalizedSize, normalizedSize, hosc]

/-- Linear combinations of admissible pairs are admissible, and the size is subadditive. -/
private theorem so_admissible_sum {V : Window d} {a : CoeffField d} (σ : ℤ → ℝ) (Cδ : ℝ)
    [IsFiniteMeasure (volume.restrict V.carrier)]
    (ha : ∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict V.carrier))
    (F : Fin d → H1Function V.carrier) (G : Fin d → Vec d → Vec d)
    (h : ∀ i, IsAdmissiblePair V a (F i) (G i)) (c : Fin d → ℝ) (s : Finset (Fin d)) :
    IsAdmissiblePair V a (∑ i ∈ s, c i • F i) (∑ i ∈ s, c i • G i) ∧
      normalizedSize σ Cδ V.scale V.carrier (∑ i ∈ s, c i • F i).toFun (∑ i ∈ s, c i • G i) ≤
        ∑ i ∈ s, ENNReal.ofReal |c i| *
          normalizedSize σ Cδ V.scale V.carrier (F i).toFun (G i) ∧
      ∀ x, (∑ i ∈ s, c i • F i).grad x = ∑ i ∈ s, c i • (F i).grad x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨⟨MemLp.zero, fun φ ↦ ?_⟩, ?_, fun _ ↦ rfl⟩
    · have h1 : ∀ x, vecDot (matVecMul (a x) ((0 : H1Function V.carrier).grad x))
          (φ.toH1Function.grad x) = 0 := fun x ↦ by simp [vecDot, matVecMul]
      have h2 : ∀ x, vecDot ((0 : Vec d → Vec d) x) (φ.toH1Function.grad x) = 0 := fun x ↦ by
        simp [vecDot]
      simp only [h1, h2, integral_zero, neg_zero]
    · have h0 := AnomalousScaling.Prelim.normalizedSize_smul_abs σ Cδ V.scale V.carrier 0 0 (0 : Vec d → Vec d)
      rw [zero_smul, zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul] at h0
      exact h0.le
  | insert j s hj ih =>
    obtain ⟨hadm, hsize, hgrad⟩ := ih
    have hcj : IsAdmissiblePair V a (c j • F j) (c j • G j) := IsAdmissiblePair.smul (h j) (c j)
    simp only [Finset.sum_insert hj]
    refine ⟨⟨hcj.1.add hadm.1, fun φ ↦ ?_⟩, ?_, fun x ↦ ?_⟩
    · have hI : ∀ u : H1Function V.carrier, Integrable (fun x ↦
          vecDot (matVecMul (a x) (u.grad x)) (φ.toH1Function.grad x))
          (volume.restrict V.carrier) := fun u ↦
        AnomalousScaling.LocalStability.integrable_vecDot_matVecMul ha u.grad_memVectorL2
          φ.toH1Function.grad_memVectorL2
      have hR : ∀ g : Vec d → Vec d, MemVectorL2 V.carrier g → Integrable (fun x ↦
          vecDot (g x) (φ.toH1Function.grad x)) (volume.restrict V.carrier) := fun g hg ↦
        integrable_finsetSum _ fun k _ ↦ (memLp_pi_iff.1 hg k).integrable_mul
          (memLp_pi_iff.1 φ.toH1Function.grad_memVectorL2 k)
      have e1 : ∀ x, vecDot (matVecMul (a x) ((c j • F j + ∑ i ∈ s, c i • F i).grad x))
            (φ.toH1Function.grad x) =
          vecDot (matVecMul (a x) ((c j • F j).grad x)) (φ.toH1Function.grad x) +
            vecDot (matVecMul (a x) ((∑ i ∈ s, c i • F i).grad x))
              (φ.toH1Function.grad x) := fun x ↦ by
        rw [H1Function.add_grad]
        simp only [vecDot, matVecMul, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      have e2 : ∀ x, vecDot ((c j • G j + ∑ i ∈ s, c i • G i) x) (φ.toH1Function.grad x) =
          vecDot ((c j • G j) x) (φ.toH1Function.grad x) +
            vecDot ((∑ i ∈ s, c i • G i) x) (φ.toH1Function.grad x) := fun x ↦ by
        simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      simp only [e1, e2]
      rw [integral_add (hI _) (hI _), integral_add (hR _ hcj.1) (hR _ hadm.1), hcj.2 φ,
        hadm.2 φ, neg_add]
    · rw [H1Function.add_toFun]
      refine (AnomalousScaling.Prelim.normalizedSize_add_le σ Cδ V.scale V.carrier (c j • F j).memL2
        (∑ i ∈ s, c i • F i).memL2 _ _).trans (add_le_add (le_of_eq ?_) hsize)
      rw [H1Function.smul_toFun]
      exact AnomalousScaling.Prelim.normalizedSize_smul_abs σ Cδ V.scale V.carrier (c j) (F j).toFun (G j)
    · rw [H1Function.add_grad, H1Function.smul_grad]
      simp only [hgrad]

/-- The cell averages of a linear combination of gradients. -/
private theorem so_average_sum {S : Set (Vec d)} [IsFiniteMeasure (volume.restrict S)]
    (G : Fin d → Vec d → Vec d) (hG : ∀ i, MemVectorL2 S (G i)) (c : Fin d → ℝ) :
    volumeAverageVec S (fun x ↦ ∑ i, c i • G i x) =
      ∑ i, c i • volumeAverageVec S (G i) := by
  funext k
  have hI : ∀ i, Integrable (fun x ↦ c i * G i x k) (volume.restrict S) := fun i ↦
    ((memLp_pi_iff.1 (hG i) k).integrable one_le_two).const_mul (c i)
  simp only [volumeAverageVec, volumeAverage, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun i _ ↦ hI i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul]; ring

private theorem so_average_sub {S : Set (Vec d)} [IsFiniteMeasure (volume.restrict S)]
    {F G : Vec d → Vec d} (hF : MemVectorL2 S F) (hG : MemVectorL2 S G) :
    volumeAverageVec S (fun x ↦ F x - G x) = volumeAverageVec S F - volumeAverageVec S G := by
  funext k
  simp only [volumeAverageVec, volumeAverage, Pi.sub_apply]
  rw [integral_sub ((memLp_pi_iff.1 hF k).integrable one_le_two)
    ((memLp_pi_iff.1 hG k).integrable one_le_two), mul_sub]

private theorem so_child_centres {n k0 k l : ℤ} (hs : n + 2 ≤ k0 ∧ k0 ≤ k ∧ k ≤ l)
    (i : pairIndex d n k0 k l) {z : Fin d → ℤ} (hz : z ∈ cellIndex d n (k - 2)) :
    soCentre n k (i.1.1 + z) = i.1.1 ∧ soCentre n l (i.1.1 + z) = 0 := by
  have hk : n + 2 ≤ k := hs.1.trans hs.2.1
  have hmem : i.1.1 + z ∈ cellIndex d n (l - 2) := by
    have h := sub_mem_cellIndex (by omega : k - 2 ≤ l - 2) (w := i.1.1 + z) (v := i.1.1) (x := 0)
      (by rwa [add_sub_cancel_left]) (by simpa using i.2.1)
    simpa using h
  exact ⟨soCentre_eq hk i.2.1.1 (by rwa [add_sub_cancel_left]),
    soCentre_eq (hk.trans hs.2.2) (fun _ ↦ dvd_zero _) (by rwa [sub_zero])⟩

/-- On the cells of the child, `T_s` is the block fresh matrix of the child, and the windows
`V_{s-1}`, `V_s` are the child and the parent. -/
theorem soFresh_child (M : ABKModel d) {n k0 k l : ℤ}
    (hs : n + 2 ≤ k0 ∧ k0 ≤ k ∧ k ≤ l) (i : pairIndex d n k0 k l) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d n (k - 2)) (ω : ℤ → ShellField d) :
    soFresh M (hs.1.trans hs.2.1) hs.2.2 (i.1.1 + z) ω = blockFresh M hs i ω := by
  have hc := so_child_centres hs i hz
  have key : ∀ (x y : Fin d → ℤ) (_ : x = 0) (_ : y = i.1.1)
      (h : MeasurableSet (cube (latticePt n y) (k - 2)) ∧
        cube (latticePt n y) (k - 2) ⊆ cube (latticePt n x) l ∧
        0 < volume (cube (latticePt n y) (k - 2))),
      freshMatrix M (latticePt n x) l (l - k).toNat (cube (latticePt n y) (k - 2)) h ω =
        blockFresh M hs i ω := by
    rintro x y rfl rfl h
    rfl
  exact key _ _ hc.2 hc.1 _

/-- The remainder of the chain at a cell of the child, as a transposed defect applied to `e'`,
and the averages of `∇u - ∇v` over that cell. -/
private theorem so_cell_average [NeZero d] (M : ABKModel d) {n k0 k l : ℤ}
    (hs : n + 2 ≤ k0 ∧ k0 ≤ k ∧ k ≤ l) (i : pairIndex d n k0 k l) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d n (k - 2)) (e' : Vec d) (ω : ℤ → ShellField d) :
    ∃ D : Mat d, soRem M (hs.1.trans hs.2.1) hs.2.2 e' (i.1.1 + z) ω =
        matVecMul (matTranspose D) e' ∧
      ∀ ξ, matVecMul D ξ =
        cubeAverage M.nu_pos l (latticePt n (0 : Fin d → ℤ)) ω
            (cube (latticePt n (i.1.1 + z)) n) ξ -
          cubeAverage M.nu_pos k (latticePt n i.1.1) ω (cube (latticePt n (i.1.1 + z)) n)
            (matVecMul (1 + blockFresh M hs i ω) ξ) := by
  have hk : n + 2 ≤ k := hs.1.trans hs.2.1
  have hl : n + 2 ≤ l := hk.trans hs.2.2
  obtain ⟨hck, hcl⟩ := so_child_centres hs i hz
  have hfresh := soFresh_child M hs i hz ω
  obtain ⟨Q1, hQ1⟩ : ∃ Q, Q = cellMatrix M.nu_pos hl (sub_soCentre_mem hl (i.1.1 + z)) ω :=
    ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q, Q = cellMatrix M.nu_pos hk (sub_soCentre_mem hk (i.1.1 + z)) ω :=
    ⟨_, rfl⟩
  have h1 := (eq_cellMatrix_iff M.nu_pos _ _ ω Q1).1 hQ1
  have h2 := (eq_cellMatrix_iff M.nu_pos _ _ ω Q2).1 hQ2
  rw [hcl] at h1
  rw [hck] at h2
  refine ⟨Q1 - Q2 * (1 + blockFresh M hs i ω), ?_, fun ξ ↦ ?_⟩
  · rw [soRem, soEta, soEta, ← hQ1, ← hQ2, hfresh]
    exact so_transpose_defect _ _ _ _
  · refine (Matrix.sub_mulVec _ _ ξ).trans (congrArg₂ (· - ·) (h1 ξ) ?_)
    exact (Matrix.mulVec_mulVec ξ _ _).symm.trans (h2 _)

/-- **The linear pair of a window.** `κ` is `1/d` where the size bound of the two-level
comparison holds, and zero elsewhere. -/
theorem so_window_pair [NeZero d] (M : ABKModel d) {n k0 k l : ℤ}
    (hs : n + 2 ≤ k0 ∧ k0 ≤ k ∧ k ≤ l) (i : pairIndex d n k0 k l) (Cδ : ℝ)
    (Y : (ℤ → ShellField d) → ℝ≥0∞) (e' : Vec d) :
    ∃ (φ : (ℤ → ShellField d) → Vec d →ₗ[ℝ] H1Function (childWindow hs i).carrier)
      (g : (ℤ → ShellField d) → Vec d →ₗ[ℝ] (Vec d → Vec d))
      (κ : (ℤ → ShellField d) → ℝ),
      (∀ ω ξ, IsAdmissiblePair (childWindow hs i)
        (coeffField M.nu (childWindow hs i).scale ω) (φ ω ξ) (g ω ξ)) ∧
      (∀ ω ξ, normalizedSize (sigmaBar M) Cδ (childWindow hs i).scale (childWindow hs i).carrier
        (φ ω ξ).toFun (g ω ξ) ≤ Y ω * ENNReal.ofReal (vecNorm ξ)) ∧
      (∀ ω z, z ∈ cellIndex d n (k - 2) → ∀ ξ,
        vecDot (κ ω • soRem M (hs.1.trans hs.2.1) hs.2.2 e' (i.1.1 + z) ω) ξ =
          vecDot e' (volumeAverageVec (cube ((childWindow hs i).centre +
            (3 : ℝ) ^ n • fun j ↦ (z j : ℝ)) n) (φ ω ξ).grad)) ∧
      ∀ ω, (∀ ξ : Vec d, normalizedSize (sigmaBar M) Cδ k (cube (latticePt n i.1.1) k)
        (twoW M hs i ω ξ) (twoG M n k l i.1.1 ω ξ) ≤ Y ω * ENNReal.ofReal (vecNorm ξ)) →
        κ ω = (d : ℝ)⁻¹ := by
  classical
  have hWz : (childWindow hs i).carrier = cube (latticePt n i.1.1) k := compare_rotCube_one _ _
  have hV : IsOpenBoundedConvexDomain (childWindow hs i).carrier :=
    isOpenBoundedConvexDomain_rotCube (childWindow hs i).rot.2 _ _
  have hVb : Bornology.IsBounded (childWindow hs i).carrier :=
    (rotCube_isDomain (childWindow hs i).rot.2 _ _).2.1
  have : IsFiniteMeasure (volume.restrict (childWindow hs i).carrier) :=
    isFiniteMeasure_restrict.2 hVb.measure_lt_top.ne
  have hVD : cube (latticePt n i.1.1) k ⊆ cube (latticePt n (0 : Fin d → ℤ)) l :=
    (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
  have hrep := fun (ω : ℤ → ShellField d) (j : Fin d) ↦
    AnomalousScaling.LocalStability.pairings_exists_two_level_rep M hs i hVD ω (basisVec j) hV hWz.subset
  choose Fu Fw hu hw hugrad hwgrad hueq hweq using hrep
  have hG : ∀ ω ξ, MemVectorL2 (childWindow hs i).carrier (twoG M n k l i.1.1 ω ξ) :=
    fun ω ξ ↦ hWz.symm ▸ (two_c_memL2 M hs i ω ξ).1
  have hadm : ∀ ω j, IsAdmissiblePair (childWindow hs i) (coeffField M.nu k ω) (Fw ω j)
      (twoG M n k l i.1.1 ω (basisVec j)) := fun ω j ↦ ⟨hG ω _, hweq ω j⟩
  have ha : ∀ ω : ℤ → ShellField d, ∀ a b, MemLp (fun x ↦ coeffField M.nu k ω x a b) ⊤
      (volume.restrict (childWindow hs i).carrier) := fun ω ↦
    (coeffField_isUniformlyElliptic M.nu_pos k ω hVb).1
  have hsum := fun ω (c : Fin d → ℝ) ↦ so_admissible_sum (sigmaBar M) Cδ (ha ω) (Fw ω)
    (fun j ↦ twoG M n k l i.1.1 ω (basisVec j)) (hadm ω) c Finset.univ
  obtain ⟨good, hgood⟩ : ∃ good : (ℤ → ShellField d) → Prop, good = fun ω ↦ ∀ ξ : Vec d,
      normalizedSize (sigmaBar M) Cδ k (cube (latticePt n i.1.1) k) (twoW M hs i ω ξ)
        (twoG M n k l i.1.1 ω ξ) ≤ Y ω * ENNReal.ofReal (vecNorm ξ) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : (ℤ → ShellField d) → ℝ,
      κ = fun ω ↦ if good ω then (d : ℝ)⁻¹ else 0 := ⟨_, rfl⟩
  refine ⟨fun ω ↦ κ ω • Fintype.linearCombination ℝ (Fw ω),
    fun ω ↦ κ ω • Fintype.linearCombination ℝ
      (fun j ↦ twoG M n k l i.1.1 ω (basisVec j)), κ, fun ω ξ ↦ ?_, fun ω ξ ↦ ?_,
    fun ω z hz ξ ↦ ?_, fun ω h ↦ ?_⟩
  · exact IsAdmissiblePair.smul (hsum ω ξ).1 (κ ω)
  · have hnorm := AnomalousScaling.Prelim.normalizedSize_smul_abs (sigmaBar M) Cδ k
      (childWindow hs i).carrier (κ ω) (∑ j, ξ j • Fw ω j).toFun
      (∑ j, ξ j • twoG M n k l i.1.1 ω (basisVec j))
    simp only [LinearMap.smul_apply, Fintype.linearCombination_apply, H1Function.smul_toFun]
    refine hnorm.le.trans ?_
    by_cases hg : good ω
    swap
    · simp [hκ, hg]
    have hb : ∀ j, normalizedSize (sigmaBar M) Cδ k (childWindow hs i).carrier (Fw ω j).toFun
        (twoG M n k l i.1.1 ω (basisVec j)) ≤ Y ω := fun j ↦ by
      rw [so_normalizedSize_congr _ _ _ _ (hw ω j), hWz]
      rw [hgood] at hg
      have h1 : vecNorm (basisVec j : Vec d) = 1 := by
        have h := PiLp.norm_single (p := 2) (β := fun _ : Fin d ↦ ℝ) j (1 : ℝ)
        rwa [norm_one] at h
      exact (hg (basisVec j)).trans_eq (by rw [h1, ENNReal.ofReal_one, mul_one])
    have hxi : ∀ j, |ξ j| ≤ vecNorm ξ := fun j ↦ PiLp.norm_apply_le (WithLp.toLp 2 ξ) j
    have hS : normalizedSize (sigmaBar M) Cδ k (childWindow hs i).carrier
        (∑ j, ξ j • Fw ω j).toFun (∑ j, ξ j • twoG M n k l i.1.1 ω (basisVec j)) ≤
          (d : ℝ≥0∞) * (ENNReal.ofReal (vecNorm ξ) * Y ω) := by
      refine (hsum ω ξ).2.1.trans ((Finset.sum_le_sum fun j _ ↦
        mul_le_mul' (ENNReal.ofReal_le_ofReal (hxi j)) (hb j)).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
    have hκd : ENNReal.ofReal |κ ω| * (d : ℝ≥0∞) = 1 := by
      simp only [hκ, ite_eq_left hg]
      rw [abs_of_pos (inv_pos.2 hd0), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (inv_pos.2 hd0).le, inv_mul_cancel₀ hd0.ne', ENNReal.ofReal_one]
    refine (mul_le_mul' le_rfl hS).trans_eq ?_
    rw [← mul_assoc, hκd, one_mul, mul_comm]
  · obtain ⟨D, hD, hDξ⟩ := so_cell_average M hs i hz e' ω
    have hpt : (childWindow hs i).centre + (3 : ℝ) ^ n • (fun j ↦ (z j : ℝ)) =
        latticePt n (i.1.1 + z) := by
      change latticePt n i.1.1 + latticePt n z = _
      funext j
      simp [latticePt, mul_add]
    rw [hpt]
    obtain ⟨S, hS⟩ : ∃ S, S = cube (latticePt n (i.1.1 + z)) n := ⟨_, rfl⟩
    rw [← hS] at hDξ ⊢
    have hSV : S ⊆ (childWindow hs i).carrier := by
      rw [hS, hWz]
      refine (subcube_subset_cube (n := n) (k := n + 2) (k' := n) (l := k) (v := i.1.1 + z)
        (x := i.1.1) (by omega) (hs.1.trans hs.2.1) ?_).2.1
      rw [add_sub_cancel_left, show n + 2 - 2 = n by omega]
      refine ⟨fun _ ↦ ?_, hz⟩
      rw [sub_self, Int.toNat_zero, pow_zero]
      exact one_dvd _
    have : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_of_le _ (Measure.restrict_mono hSV le_rfl)
    have hmono : ∀ {F : Vec d → Vec d}, MemVectorL2 (childWindow hs i).carrier F →
        MemVectorL2 S F := fun h ↦ h.mono_measure (Measure.restrict_mono hSV le_rfl)
    have hcell : ∀ j, volumeAverageVec S (Fw ω j).grad = matVecMul D (basisVec j) := by
      intro j
      have huL := hmono ((Fu ω j).grad_memVectorL2.ae_eq (hugrad ω j))
      have hwL := hmono (Fw ω j).grad_memVectorL2
      have hae := ae_restrict_of_ae_restrict_of_subset hSV (hwgrad ω j)
      have hvL := (huL.sub hwL).ae_eq (hae.mono fun x hx ↦ by
        rw [Pi.sub_apply, hx, sub_sub_cancel])
      have havg : volumeAverageVec S (Fw ω j).grad = volumeAverageVec S (fun x ↦
          solutionGrad (cube (latticePt n (0 : Fin d → ℤ)) l) (cube_isDomain _ l)
              (coeffField M.nu l ω)
              (coeffField_isUniformlyElliptic M.nu_pos l ω (cube_isDomain _ l).2.1)
              (basisVec j) 0 x -
            solutionGrad (cube (latticePt n i.1.1) k) (cube_isDomain _ k) (coeffField M.nu k ω)
              (coeffField_isUniformlyElliptic M.nu_pos k ω (cube_isDomain _ k).2.1)
              (matVecMul (1 + blockFresh M hs i ω) (basisVec j)) 0 x) := by
        funext a
        simp only [volumeAverageVec, volumeAverage]
        refine congrArg _ (integral_congr_ae (hae.mono fun x hx ↦ ?_))
        exact congrFun hx a
      rw [havg, so_average_sub huL hvL, hDξ]
      rfl
    have hgrad : (κ ω • ∑ j, ξ j • Fw ω j).grad = fun x ↦ κ ω • ∑ j, ξ j • (Fw ω j).grad x := by
      funext x
      rw [H1Function.smul_grad]
      exact congrArg (κ ω • ·) ((hsum ω ξ).2.2 x)
    have havg : volumeAverageVec S (κ ω • ∑ j, ξ j • Fw ω j).grad = κ ω • matVecMul D ξ := by
      rw [hgrad]
      have h := so_average_sum (S := S) (fun j ↦ (Fw ω j).grad)
        (fun j ↦ hmono (Fw ω j).grad_memVectorL2) (fun j ↦ κ ω * ξ j)
      simp only [mul_smul, ← Finset.smul_sum] at h
      rw [h]
      refine congrArg (κ ω • ·) ?_
      simp only [hcell]
      funext a
      simp [matVecMul, basisVec, Pi.single_apply, Finset.sum_apply, mul_comm]
    simp only [LinearMap.smul_apply, Fintype.linearCombination_apply]
    rw [havg, hD]
    have ht : vecDot (matVecMul (matTranspose D) e') ξ = vecDot e' (matVecMul D ξ) := by
      change dotProduct (D.transpose.mulVec e') ξ = dotProduct e' (D.mulVec ξ)
      rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    change dotProduct (κ ω • matVecMul (matTranspose D) e') ξ =
      dotProduct e' (κ ω • matVecMul D ξ)
    rw [smul_dotProduct, dotProduct_smul]
    exact congrArg (κ ω • ·) ht
  · have hg : good ω := by
      rw [hgood]
      exact h
    simp only [hκ]
    exact ite_eq_left hg

end AnomalousScaling.SecondOrder
