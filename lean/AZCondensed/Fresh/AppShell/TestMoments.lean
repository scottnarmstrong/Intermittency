module

public import AZCondensed.Fresh.AppShell.ShellTensor
public import AZCondensed.Frozen.Defs.IsShellModel
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import AZCondensed.Fresh.LocalIntegrals.LocalIntegrals
import AZCondensed.Fresh.Sums2.Moments
import AZCondensed.Fresh.Shell.Colouring
import AZCondensed.Prelim.Grid.Cover
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.LocalScaledDatumEnergy
import AZCondensed.Frozen.eq_solution_iff
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice

/-! Deterministic linear-test moments via the finite-range colouring. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.CubeCalderonZygmund
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise

namespace AZCondensed

variable {d : ℕ}

private theorem shellCellIndex_zero_eq (m : ℕ) (b : Fin d → ℤ) :
    b ∈ cellIndex d 0 (m : ℤ) ↔ (fun i ↦ (b i : ℝ)) ∈ cube 0 (m : ℤ) := by
  simp only [cellIndex, cube, Set.mem_ofPred_eq, zpow_zero, one_smul, zero_vadd]

private theorem shellCell_subset (z : Vec d) (m : ℕ) {b : Fin d → ℤ}
    (hb : (fun i ↦ (b i : ℝ)) ∈ cube 0 (m : ℤ)) :
    cube (z + fun i ↦ (b i : ℝ)) 0 ⊆ cube z (m : ℤ) := by
  have hm := Prelim.latticePoint_margin (show (0 : ℤ) ≤ m by positivity)
    ((shellCellIndex_zero_eq m b).2 hb)
  apply (Prelim.cube_subset_cube_iff (show (0 : ℤ) ≤ m by positivity) _ _).2
  rw [add_sub_cancel_left]
  have hpt : triadicLatticePoint 0 b = fun i ↦ (b i : ℝ) := by
    funext i
    change (3 : ℝ) ^ (0 : ℤ) * (b i : ℝ) = _
    rw [zpow_zero, one_mul]
  rwa [hpt] at hm

private theorem shellResidueClass_finite (z : Vec d) (m : ℕ)
    (a : Fin d → Fin (1 + ⌈Real.sqrt (d : ℝ)⌉₊)) :
    Set.Finite {U : Set (Vec d) | ∃ b : Fin d → ℤ,
      (fun i ↦ (b i : ℝ)) ∈ cube 0 (m : ℤ) ∧
      (∀ i, b i % ((1 + ⌈Real.sqrt (d : ℝ)⌉₊ : ℕ) : ℤ) = (a i : ℕ)) ∧
      U = cube (z + fun i ↦ (b i : ℝ)) 0} := by
  refine ((latticeCubeFinset d 0 (m : ℤ)).finite_toSet.image
    (fun b ↦ cube (z + fun i ↦ (b i : ℝ)) 0)).subset ?_
  rintro U ⟨b, hb, _, rfl⟩
  exact ⟨b, (mem_latticeCubeFinset_iff (by positivity) b).2 ((shellCellIndex_zero_eq m b).2 hb), rfl⟩

private theorem lpNorm_two_sq_eq_integral {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf]
  norm_num only [ENNReal.toReal_ofNat]
  simp only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  norm_num only [Nat.cast_ofNat]
  rw [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Equation (4.11). The moment of the sum of the shell integrals in one residue class is bounded by
the deterministic gradient's L² norm. -/
theorem residue_class_shell_integral_moment (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (z : Vec d) (m : ℕ) (v : ZeroTraceSobolev (cube z (m : ℤ))) (e : Vec d),
        Book.Ch02.vecNorm e = 1 →
      let N := 1 + ⌈Real.sqrt (d : ℝ)⌉₊
      ∀ a : Fin d → Fin N,
        let A := {U : Set (Vec d) | ∃ b : Fin d → ℤ,
          (fun i ↦ (b i : ℝ)) ∈ cube 0 (m : ℤ) ∧
          (∀ i, b i % (N : ℤ) = (a i : ℕ)) ∧ U = cube (z + fun i ↦ (b i : ℝ)) 0}
        let g := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)
        let X := fun (ω : ℤ → ShellField d) ↦ ∑ᶠ U : A,
          ∫ x in U.val, vecDot (g x) (matVecMul (ω 0 x) e)
        ∀ q : ℝ, 1 ≤ q →
          MemLp X (ENNReal.ofReal q) M.P.toMeasure ∧
          eLpNorm X (ENNReal.ofReal q) M.P.toMeasure ≤
            ENNReal.ofReal (C * Real.sqrt q) * eLpNorm (hilbertifyVecField g) 2
              (volume.restrict (cube z (m : ℤ))) := by
  obtain ⟨C₀, hC₀, hlocal⟩ := Fresh.localShellIntegrals_indep_symmetric_moment d hd
  obtain ⟨C₁, hC₁, hsum⟩ := Fresh.Sums2.exists_integral_abs_sum_rpow_le
  refine ⟨C₁ * C₀, by positivity, ?_⟩
  intro M γ cstar hM z m v e he N a A g X q hq
  classical
  let Q := cube z (m : ℤ)
  have hAfinite : Set.Finite A := shellResidueClass_finite z m a
  let : Fintype A := hAfinite.fintype
  let Y (U : A) (ω : ℤ → ShellField d) := ∫ x in U.val, vecDot (g x) (matVecMul (ω 0 x) e)
  have hX : X = fun ω ↦ ∑ U : A, Y U ω := by
    funext ω
    exact finsum_eq_sum_of_fintype (fun U : A ↦ Y U ω)
  obtain ⟨hind, hY⟩ := hlocal M γ cstar hM z m v e he a
  have hU (U : A) : MeasurableSet U.val := by
    obtain ⟨b, _, _, h⟩ := U.property
    rw [h]
    exact (Model.cube_isDomain _ _).1.measurableSet
  have hsub (U : A) : U.val ⊆ Q := by
    obtain ⟨b, hb, _, h⟩ := U.property
    rw [h]
    exact shellCell_subset z m hb
  have hdis : Pairwise (fun U V : A ↦ Disjoint U.val V.val) := by
    intro U V hne
    refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
    have h := (Fresh.Shell.unitCube_residue_partition z m).2.2 a U.val V.val U.property
      V.property (fun eq ↦ hne (Subtype.ext eq)) x hx x hx'
    rw [sub_self, show Book.Ch02.vecNorm (0 : Vec d) = 0 by simp [Book.Ch02.vecNorm]] at h
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    exact (not_le_of_gt (Real.sqrt_pos.2 hd')) h
  let p := ENNReal.ofReal q
  have hp0 : p ≠ 0 := by simp [p, show 0 < q by linarith]
  have hpt : p ≠ ⊤ := ENNReal.ofReal_ne_top
  let f := hilbertifyVecField g
  have hf : MemLp f 2 (volume.restrict Q) := memHilbertVectorL2_hilbertifyVecField (Lp.memLp g)
  have hfU (U : A) : MemLp f 2 (volume.restrict U.val) :=
    hf.mono_measure (Measure.restrict_mono (hsub U) le_rfl)
  let b (U : A) := C₀ * lpNorm f 2 (volume.restrict U.val)
  have hYmem (U : A) (r : ℝ) (hr : 1 ≤ r) := (hY U).2.2 r hr
  have hsym (U : A) : IdentDistrib (Y U) (fun ω ↦ -Y U ω) M.P.toMeasure M.P.toMeasure :=
    ⟨(hYmem U 1 le_rfl).1.aemeasurable, (hYmem U 1 le_rfl).1.aemeasurable.neg, (hY U).2.1⟩
  have hYm (U : A) (r : ℝ) (hr : 1 ≤ r) :
      Integrable (fun ω ↦ |Y U ω| ^ r) M.P.toMeasure ∧
      (∫ ω, |Y U ω| ^ r ∂M.P.toMeasure) ^ (1 / r) ≤ b U * Real.sqrt r := by
    obtain ⟨hi, hle⟩ := hYmem U r hr
    have hr0 : 0 < r := by linarith
    have hp' : ENNReal.ofReal r ≠ 0 := by simp [hr0]
    have hr' : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0.le
    change eLpNorm (Y U) (ENNReal.ofReal r) M.P.toMeasure ≤
      ENNReal.ofReal (C₀ * Real.sqrt r) * eLpNorm f 2 (volume.restrict U.val) at hle
    rw [← ofReal_lpNorm hi, ← ofReal_lpNorm (hfU U), ← ENNReal.ofReal_mul (by positivity)] at hle
    have hn : 0 ≤ C₀ * Real.sqrt r * lpNorm f 2 (volume.restrict U.val) :=
      mul_nonneg (mul_nonneg hC₀.le (Real.sqrt_nonneg _)) lpNorm_nonneg
    have hrbound := (ENNReal.ofReal_le_ofReal_iff hn).1 hle
    change lpNorm (Y U) (ENNReal.ofReal r) M.P.toMeasure ≤ _ at hrbound
    change MemLp (Y U) (ENNReal.ofReal r) M.P.toMeasure at hi
    rw [lpNorm_eq_integral_norm_rpow_toReal hp' ENNReal.ofReal_ne_top hi.aestronglyMeasurable,
      hr', ← one_div] at hrbound
    simp only [Real.norm_eq_abs] at hrbound
    refine ⟨?_, hrbound.trans_eq (by dsimp [b]; ring)⟩
    simpa only [Real.norm_eq_abs, hr'] using hi.integrable_norm_rpow hp' ENNReal.ofReal_ne_top
  obtain ⟨hi, hle⟩ := hsum Y b hind hsym hYm q hq
  have hXm : AEStronglyMeasurable X M.P.toMeasure := by
    rw [hX]
    exact Finset.aestronglyMeasurable_fun_sum _ fun U _ ↦ (hYmem U q hq).1.aestronglyMeasurable
  have hmem : MemLp X p M.P.toMeasure := by
    apply (integrable_norm_rpow_iff hXm hp0 hpt).1
    simpa only [hX, Real.norm_eq_abs, p, ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using hi
  have henergy : ∑ U : A, lpNorm f 2 (volume.restrict U.val) ^ 2 ≤
      lpNorm f 2 (volume.restrict Q) ^ 2 := by
    simp_rw [lpNorm_two_sq_eq_integral (hfU _).aestronglyMeasurable]
    rw [lpNorm_two_sq_eq_integral hf.aestronglyMeasurable]
    have hf2 : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) Q := hf.norm.integrable_sq
    rw [← integral_iUnion_fintype hU hdis (fun U ↦ hf2.mono_set (hsub U))]
    exact setIntegral_mono_set hf2 (.of_forall fun _ ↦ sq_nonneg _) (.of_forall (Set.iUnion_subset hsub))
  have hb : Real.sqrt (∑ U : A, b U ^ 2) ≤ C₀ * lpNorm f 2 (volume.restrict Q) := by
    have h := mul_le_mul_of_nonneg_left henergy (sq_nonneg C₀)
    simp only [b, mul_pow, ← Finset.mul_sum] 
    rw [Real.sqrt_mul (sq_nonneg C₀), Real.sqrt_sq hC₀.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨lpNorm_nonneg, henergy⟩) hC₀.le
  refine ⟨hmem, ?_⟩
  change eLpNorm X p M.P.toMeasure ≤ ENNReal.ofReal (C₁ * C₀ * Real.sqrt q) * eLpNorm f 2 (volume.restrict Q)
  rw [← ofReal_lpNorm hmem, ← ofReal_lpNorm hf, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hpt hXm, hX]
  change (∫ x, ‖∑ U : A, Y U x‖ ^ (ENNReal.ofReal q).toReal ∂M.P.toMeasure) ^
    (ENNReal.ofReal q).toReal⁻¹ ≤ _
  simp_rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ q), Real.norm_eq_abs, ← one_div]
  calc
    _ ≤ C₁ * Real.sqrt q * Real.sqrt (∑ U : A, b U ^ 2) := hle
    _ ≤ C₁ * Real.sqrt q * (C₀ * lpNorm f 2 (volume.restrict Q)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring


private theorem shellCell_disjoint (z : Vec d) {b b' : Fin d → ℤ} (hne : b ≠ b') :
    Disjoint (cube (z + fun i ↦ (b i : ℝ)) 0) (cube (z + fun i ↦ (b' i : ℝ)) 0) := by
  refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have h₁ := Prelim.mem_cube_iff_coord.1 hx i
  have h₂ := Prelim.mem_cube_iff_coord.1 hx' i
  simp only [Pi.add_apply, zpow_zero, mul_one, abs_lt] at h₁ h₂
  have hlow : (-1 : ℝ) < (b i : ℝ) - b' i := by linarith
  have hhigh : (b i : ℝ) - b' i < 1 := by linarith
  have hl : (-1 : ℤ) < b i - b' i := by exact_mod_cast hlow
  have hh : b i - b' i < (1 : ℤ) := by exact_mod_cast hhigh
  omega

private theorem shellPoisson_energy {Q : Set (Vec d)} (H : VectorL2 Q)
    (v : ZeroTraceSobolev Q)
    (hv : (∫ x in Q, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) =
      ∫ x in Q, vecDot (H x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v) x)) :
    eLpNorm (hilbertifyVecField (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)))
      2 (volume.restrict Q) ≤ eLpNorm (hilbertifyVecField H) 2 (volume.restrict Q) := by
  let G := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v)
  let a := toHilbertVectorL2OfVecField (Lp.memLp (G : VectorL2 Q))
  let b := toHilbertVectorL2OfVecField (Lp.memLp H)
  have he : inner ℝ a a = inner ℝ b a :=
    (inner_toHilbertVectorL2OfVecField_eq_integral _ _).trans
      (hv.trans (inner_toHilbertVectorL2OfVecField_eq_integral _ _).symm)
  rw [eLpNorm_hilbertifyVecField_two_eq_ofReal_norm_toHilbertVectorL2 (Lp.memLp G),
    eLpNorm_hilbertifyVecField_two_eq_ofReal_norm_toHilbertVectorL2 (Lp.memLp H)]
  apply ENNReal.ofReal_le_ofReal
  change ‖a‖ ≤ ‖b‖
  have hn := abs_real_inner_le_norm b a
  rw [← he, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at hn
  rcases (norm_nonneg a).eq_or_lt with h | h
  · rw [← h]
    exact norm_nonneg b
  · exact le_of_mul_le_mul_right hn h

private theorem shell_unitCell_volume (z : Vec d) : volume (cube z 0) = 1 := by
  have hfin : volume (cube z 0) ≠ ⊤ := (Model.cube_isDomain z 0).2.1.measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin, Prelim.volume_cube_toReal, zpow_zero, one_pow, ENNReal.ofReal_one]

private theorem shell_coloured_integral (z : Vec d) (m : ℕ) {f : Vec d → ℝ}
    (hf : IntegrableOn f (cube z (m : ℤ))) :
    let N := 1 + ⌈Real.sqrt (d : ℝ)⌉₊
    let A := fun a : Fin d → Fin N ↦ {U : Set (Vec d) | ∃ b : Fin d → ℤ,
      (fun i ↦ (b i : ℝ)) ∈ cube 0 (m : ℤ) ∧
      (∀ i, b i % (N : ℤ) = (a i : ℕ)) ∧ U = cube (z + fun i ↦ (b i : ℝ)) 0}
    (∫ x in cube z (m : ℤ), f x) = ∑ a, ∑ᶠ U : A a, ∫ x in U.val, f x := by
  classical
  intro N A
  let Q := cube z (m : ℤ)
  let B (a : Fin d → Fin N) := ⋃ U : A a, U.val
  have hAfin (a : Fin d → Fin N) : Set.Finite (A a) := shellResidueClass_finite z m a
  let F (a : Fin d → Fin N) : Fintype (A a) := (hAfin a).fintype
  have hU (a : Fin d → Fin N) (U : A a) : MeasurableSet U.val := by
    obtain ⟨b, _, _, h⟩ := U.property
    rw [h]
    exact (Model.cube_isDomain _ _).1.measurableSet
  have hsub (a : Fin d → Fin N) (U : A a) : U.val ⊆ Q := by
    obtain ⟨b, hb, _, h⟩ := U.property
    rw [h]
    exact shellCell_subset z m hb
  have hcellDisj (a a' : Fin d → Fin N) (U : A a) (V : A a') (hne : U.val ≠ V.val) :
      Disjoint U.val V.val := by
    obtain ⟨b, _, _, hb⟩ := U.property
    obtain ⟨b', _, _, hb'⟩ := V.property
    rw [hb, hb']
    exact shellCell_disjoint z fun h ↦ hne (hb.trans (h ▸ hb'.symm))
  have hBm (a : Fin d → Fin N) : MeasurableSet (B a) := by
    let : Fintype (A a) := F a
    exact MeasurableSet.iUnion (hU a)
  have hBsub (a : Fin d → Fin N) : B a ⊆ Q := Set.iUnion_subset (hsub a)
  have hBdisj : Pairwise (fun a a' ↦ Disjoint (B a) (B a')) := by
    intro a a' hne
    refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
    obtain ⟨U, hxu⟩ := Set.mem_iUnion.1 hx
    obtain ⟨V, hxv⟩ := Set.mem_iUnion.1 hx'
    have hneUV : U.val ≠ V.val := fun h ↦
      Set.disjoint_left.1 ((Fresh.Shell.unitCube_residue_partition z m).2.1
        (Set.mem_univ a) (Set.mem_univ a') hne) U.property (h ▸ V.property)
    exact Set.disjoint_left.1 (hcellDisj a a' U V hneUV) hxu hxv
  let K := latticeCubeFinset d 0 (m : ℤ)
  let D (b : K) := cube (z + fun i ↦ (b.val i : ℝ)) 0
  have hK (b : K) : (fun i ↦ (b.val i : ℝ)) ∈ cube 0 (m : ℤ) :=
    (shellCellIndex_zero_eq m b.val).1 ((mem_latticeCubeFinset_iff (by positivity) b.val).1 b.property)
  have hDunion : (⋃ a, B a) = ⋃ b : K, D b := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
      obtain ⟨U, hu⟩ := Set.mem_iUnion.1 ha
      obtain ⟨b, hb, _, h⟩ := U.property
      refine Set.mem_iUnion.2 ⟨⟨b, (mem_latticeCubeFinset_iff (by positivity) b).2
        ((shellCellIndex_zero_eq m b).2 hb)⟩, ?_⟩
      simpa only [D, ← h] using hu
    · intro hx
      obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hx
      have hm : D b ∈ {U : Set (Vec d) | ∃ v : Fin d → ℤ,
        (fun i ↦ (v i : ℝ)) ∈ cube 0 (m : ℤ) ∧ U = cube (z + fun i ↦ (v i : ℝ)) 0} :=
        ⟨b.val, hK b, rfl⟩
      rw [(Fresh.Shell.unitCube_residue_partition z m).1] at hm
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hm
      exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨⟨D b, ha⟩, hb⟩⟩
  have hDdisj : Pairwise (fun b b' : K ↦ Disjoint (D b) (D b')) := fun _ _ h ↦
    shellCell_disjoint z (fun h' ↦ h (Subtype.ext h'))
  have hBvol : volume (⋃ a, B a) = volume Q := by
    rw [hDunion, measure_iUnion hDdisj (fun b ↦ (Model.cube_isDomain _ _).1.measurableSet)]
    simp only [D, shell_unitCell_volume, tsum_fintype, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_coe]
    have hfin : volume Q ≠ ⊤ := (Model.cube_isDomain z m).2.1.measure_lt_top.ne
    rw [← ENNReal.ofReal_toReal hfin, show Q = cube z (m : ℤ) from rfl, Prelim.volume_cube_toReal,
      zpow_natCast, ← pow_mul, show K.card = 3 ^ (d * m) by
        simpa [K, pow_mul] using latticeCubeFinset_card (d := d) (show (0 : ℤ) ≤ m by positivity)]
    simp [mul_comm]
  have hUeq : (⋃ a, B a) =ᵐ[volume] Q := by
    have hsubset : (⋃ a, B a) ⊆ Q := Set.iUnion_subset hBsub
    have hfin : volume (⋃ a, B a) ≠ ⊤ := hBvol ▸ (Model.cube_isDomain z m).2.1.measure_lt_top.ne
    have hz : volume (Q \ ⋃ a, B a) = 0 := by
      rw [measure_sdiff hsubset (MeasurableSet.iUnion hBm).nullMeasurableSet hfin, hBvol, tsub_self]
    have ha : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ Q \ ⋃ a, B a := ae_iff.2 (by rw [show {x | ¬ x ∉ Q \ ⋃ a, B a} = Q \ ⋃ a, B a by ext x; simp]; exact hz)
    filter_upwards [ha] with x hx
    exact propext ⟨fun h ↦ hsubset h, fun h ↦ by_contra fun hn ↦ hx ⟨h, hn⟩⟩
  rw [← Measure.restrict_congr_set hUeq, integral_iUnion_fintype hBm hBdisj (fun a ↦ hf.mono_set (hBsub a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let : Fintype (A a) := F a
  rw [finsum_eq_sum_of_fintype (fun U : A a ↦ ∫ x in U.val, f x)]
  exact integral_iUnion_fintype (hU a)
    (fun U V hne ↦ hcellDisj a a U V (fun h ↦ hne (Subtype.ext h)))
    (fun U ↦ hf.mono_set (hsub a U))

/-- Equation (4.12). The deterministic L² test of the zero-shell Dirichlet response has the
subgaussian moment bound given by the L² norm of the test. -/
theorem one_shell_tensor_test_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (γ cstar : ℝ), IsShellModel M γ cstar →
      ∀ (z : Vec d) (m : ℕ) (H : VectorL2 (cube z (m : ℤ))) (e : Vec d),
        Book.Ch02.vecNorm e = 1 →
      let X := fun (ω : ℤ → ShellField d) ↦ ∫ x in cube z (m : ℤ),
        vecDot (H x) (matVecMul (oneShellTensor z (m : ℤ) (ω 0) x) e)
      ∀ q : ℝ, 1 ≤ q →
        MemLp X (ENNReal.ofReal q) M.P.toMeasure ∧
        eLpNorm X (ENNReal.ofReal q) M.P.toMeasure ≤
          ENNReal.ofReal (C * Real.sqrt q) *
            eLpNorm (hilbertifyVecField H) 2 (volume.restrict (cube z (m : ℤ))) := by
  obtain ⟨C, hC, hgroup⟩ := residue_class_shell_integral_moment d hd
  let N := 1 + ⌈Real.sqrt (d : ℝ)⌉₊
  let I := Fin d → Fin N
  refine ⟨(Fintype.card I : ℝ) * C, by positivity, ?_⟩
  intro M γ cstar hM z m H e he X q hq
  classical
  let Q := cube z (m : ℤ)
  let hQ : IsOpen Q ∧ Bornology.IsBounded Q :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let v := solutionZeroTrace Q hQ _ (oneShell_identity_elliptic Q) 0 (-H)
  let G (w : ZeroTraceSobolev Q) := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)
  have hv (w : ZeroTraceSobolev Q) :
      (∫ x in Q, vecDot (G v x) (G w x)) = ∫ x in Q, vecDot (H x) (G w x) := by
    have hw := (eq_solution_iff Q hQ _ (oneShell_identity_elliptic Q) 0 (-H) v).1 rfl w
    change (∫ x in Q, vecDot (matVecMul (1 : Mat d) (0 + G v x)) (G w x)) =
      -(∫ x in Q, vecDot ((-H) x) (G w x)) at hw
    simp only [zero_add, show ∀ a : Vec d, matVecMul (1 : Mat d) a = a from Matrix.one_mulVec] at hw
    rw [hw, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg H] with x hx
    rw [hx, Pi.neg_apply]
    rw [vecDot_neg_left, neg_neg]
  have henergy := shellPoisson_energy H v (hv v)
  let A (a : I) := {U : Set (Vec d) | ∃ b : Fin d → ℤ,
    (fun i ↦ (b i : ℝ)) ∈ cube 0 (m : ℤ) ∧
    (∀ i, b i % (N : ℤ) = (a i : ℕ)) ∧ U = cube (z + fun i ↦ (b i : ℝ)) 0}
  let Y (a : I) (ω : ℤ → ShellField d) :=
    ∑ᶠ U : A a, ∫ x in U.val, vecDot (G v x) (matVecMul (ω 0 x) e)
  have hX : X = -(∑ a : I, Y a) := by
    funext ω
    have h := one_shell_tensor_dual_test z (m : ℤ) (ω 0) H v hv e
    have hi : IntegrableOn (fun x ↦ vecDot (G v x) (matVecMul (ω 0 x) e)) Q := by
      change Integrable (fun x ↦ ∑ i, G v x i * matVecMul (ω 0 x) e i) (volume.restrict Q)
      refine integrable_finsetSum _ fun i _ ↦ ?_
      let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
      exact (p.comp_memLp' (Lp.memLp (G v))).integrable_mul
        (p.comp_memLp' (oneShell_memLp_forcing hQ.2 (ω 0) e))
    simp only [Pi.neg_apply, Finset.sum_apply]
    change (∫ x in Q, vecDot (H x) (matVecMul (oneShellTensor z (m : ℤ) (ω 0) x) e)) =
      -(∑ a : I, Y a ω)
    rw [h.1, h.2, shell_coloured_integral z m hi]
  have hY (a : I) : MemLp (Y a) (ENNReal.ofReal q) M.P.toMeasure ∧
      eLpNorm (Y a) (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q) * eLpNorm (hilbertifyVecField (G v))
          2 (volume.restrict Q) := hgroup M γ cstar hM z m v e he a q hq
  have hq' : 1 ≤ ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  change MemLp X _ _ ∧ eLpNorm X _ _ ≤ _
  rw [hX, eLpNorm_neg]
  refine ⟨(memLp_finsetSum' Finset.univ (fun a _ ↦ (hY a).1)).neg, (eLpNorm_sum_le hq').trans ?_⟩
  calc
    _ ≤ ∑ _a : I, ENNReal.ofReal (C * Real.sqrt q) *
        eLpNorm (hilbertifyVecField H) 2 (volume.restrict Q) :=
      Finset.sum_le_sum fun a _ ↦ (hY a).2.trans (mul_le_mul_right henergy _)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc]

end AZCondensed
