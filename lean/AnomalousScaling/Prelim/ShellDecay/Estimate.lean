module

public import AnomalousScaling.Model.Core.Cubes
public import Homogenization.Sobolev.Foundations.AxisCube
public import Homogenization.Sobolev.Foundations.CoerciveH1
public import Homogenization.Sobolev.W1p.Definitions
public import Homogenization.Ambient.CoefficientFieldHilbert
public import Homogenization.Ambient.Euclidean
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import AnomalousScaling.Prelim.ShellDecay.Datum
import AnomalousScaling.Prelim.ShellDecay.Harmonic
import AnomalousScaling.Prelim.ShellDecay.Near
import AnomalousScaling.Prelim.ShellDecay.Norm
import AnomalousScaling.Prelim.ShellDecay.Pairing
import AnomalousScaling.Prelim.ShellLocal.Cube
import AnomalousScaling.Prelim.ShellDet.Energy
import Homogenization.Sobolev.Foundations.Cutoff.DerivativeBounds
import Homogenization.Sobolev.Foundations.CubeCalderonZygmund.LocalScaledDatumEnergy

/-!
# Algebraic decay of a gradient forced in one cell

This proves (e.pre.decay), `05-preliminaries.tex:500–508`. The energy and
local estimates control bounded distances. At large distances, localized
weights for the gradient and its derivative are evaluated by Dirichlet duality.
-/

public section

open Homogenization MeasureTheory Set Filter
open scoped ENNReal Pointwise

namespace AnomalousScaling.Prelim.ShellDecay

variable {d : ℕ}

private theorem shellCell_eq_axisCube (z : Vec d) :
    AnomalousScaling.cube z 1 = axisCube (z - fun _ => 3 / 2) 3 := by
  ext x
  rw [AnomalousScaling.cube, mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
  change (∀ i : Fin d, -(1 / 2 : ℝ) * 3 ^ (1 : ℤ) < (-z + x) i ∧
    (-z + x) i < (1 / 2 : ℝ) * 3 ^ (1 : ℤ)) ↔ _
  constructor
  · intro hx i _
    have hi := hx i
    change z i - 3 / 2 < x i ∧ x i < z i - 3 / 2 + 3
    norm_num [Pi.add_apply, Pi.neg_apply] at hi
    constructor <;> linarith only [hi.1, hi.2]
  · intro hx i
    have hi := hx i (mem_univ i)
    change z i - 3 / 2 < x i ∧ x i < z i - 3 / 2 + 3 at hi
    norm_num [Pi.add_apply, Pi.neg_apply]
    constructor <;> linarith only [hi.1, hi.2]

private theorem shellDist_eq_norm_sub (x y : Vec d) :
    euclideanDist x y = ‖HilbertVec.ofVec (x - y)‖ := by
  rw [euclideanDist_eq_norm_sub_ofVec]
  change _ = ‖HilbertVec.ofVecL d (x - y)‖
  rw [map_sub]
  rfl

private theorem shellAxisCube_diameter {b x y : Vec d} {S : ℝ}
    (hS : 0 ≤ S) (hx : x ∈ axisCube b S) (hy : y ∈ axisCube b S) :
    euclideanDist x y ≤ (d : ℝ) * S := by
  rw [shellDist_eq_norm_sub]
  refine (HilbertVec.norm_ofVec_le_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (pi_norm_le_iff_of_nonneg hS).2 fun i => ?_
  have hxi := hx i (mem_univ i)
  have hyi := hy i (mem_univ i)
  change b i < x i ∧ x i < b i + S at hxi
  change b i < y i ∧ y i < b i + S at hyi
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [hxi.1, hxi.2, hyi.1, hyi.2]

private theorem shellCell_dist {z y : Vec d} (hy : y ∈ AnomalousScaling.cube z 1) :
    euclideanDist y z ≤ (d : ℝ) * (3 / 2) := by
  rw [shellCell_eq_axisCube] at hy
  rw [shellDist_eq_norm_sub]
  refine (HilbertVec.norm_ofVec_le_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  have hi := hy i (mem_univ i)
  change z i - 3 / 2 < y i ∧ y i < z i - 3 / 2 + 3 at hi
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [hi.1, hi.2]

private theorem shellDecay_near_factor {a R q : ℝ}
    (hR : 0 ≤ R) (hRa : R ≤ a) (hq : 0 ≤ q) :
    1 ≤ (1 + a) ^ q * (1 + R) ^ (-q) := by
  have hp : 0 < (1 + R) ^ q := Real.rpow_pos_of_pos (by positivity) _
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + R), ← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
  exact Real.rpow_le_rpow (by positivity) (add_le_add_right hRa _) hq

private theorem shellDecay_far_factor {K R q : ℝ}
    (hK : 0 < K) (hR : 1 ≤ R) (hq : 0 ≤ q) :
    (R / K) ^ (-q) ≤ (2 * K) ^ q * (1 + R) ^ (-q) := by
  have hpos : 0 < (1 + R) / (2 * K) := by positivity
  have hle : (1 + R) / (2 * K) ≤ R / K := by
    rw [div_le_div_iff₀ (by positivity) hK]
    nlinarith only [mul_nonneg hK.le (sub_nonneg.mpr hR)]
  have hh := Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.mpr hq)
  refine hh.trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (show 0 ≤ 2 * K by positivity),
    div_inv_eq_mul, mul_comm]

private theorem shellGrad_eq_zero_of_zero_forcing {W : Set (Vec d)} (u : H10Function W)
    (h : ∫ y in W, vecDot (u.grad y) (u.grad y) = 0) :
    u.grad =ᵐ[volume.restrict W] 0 := by
  let v := u.toH1Function
  have hn : ‖v.gradToHilbertVectorL2‖ ^ 2 = 0 := by
    calc
      _ = v.gradientHilbertPairing v.grad_memVectorL2 := (real_inner_self_eq_norm_sq _).symm
      _ = 0 := by rw [H1Function.gradientHilbertPairing_eq_integral]; exact h
  have he : eLpNorm (hilbertifyVecField v.grad) 2 (volume.restrict W) = 0 := by
    rw [CubeCalderonZygmund.eLpNorm_hilbertify_grad_two_eq_ofReal_norm_gradToHilbertVectorL2,
      sq_eq_zero_iff.1 hn, ENNReal.ofReal_zero]
  have hae := (eLpNorm_eq_zero_iff two_ne_zero).1 he
  exact hae.mono fun _ hy => (HilbertVec.continuousLinearEquivVec d).symm.injective hy

/-- The deterministic one-cell gradient decay estimate (e.pre.decay).
The estimates use the continuous representative of the weak gradient. -/
theorem exists_dirichletShellDecay (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b z : Vec d) (S : ℝ), 0 < S →
        ∀ (v : H10Function (axisCube b S)) (G : Fin d → W1pFunction (axisCube b S) ∞),
          let F : Vec d → Vec d := fun x i => (G i).toFun x
          let A : Vec d → Mat d := fun x i j => (G i).grad x j
          let χ := (eLpNormEssSup (fun x =>
            ‖HilbertVec.ofVec (F x)‖ + ‖matToHilbertOperator d (A x)‖)
            (volume.restrict (axisCube b S))).toReal
          (∀ᵐ y ∂volume.restrict (axisCube b S), y ∉ AnomalousScaling.cube z 1 → F y = 0) →
          (∀ φ : H10Function (axisCube b S),
            ∫ y in axisCube b S, vecDot (v.grad y) (φ.grad y) =
              -(∫ y in axisCube b S, vecDot (F y) (φ.grad y))) →
          ∃ g : Vec d → Vec d, ContinuousOn g (axisCube b S) ∧
            g =ᵐ[volume.restrict (axisCube b S)] v.grad ∧
            ∀ x ∈ axisCube b S,
              ‖HilbertVec.ofVec (g x)‖ ≤ C * χ * (1 + euclideanDist x z) ^ (-(d : ℝ)) ∧
              ∀ x' ∈ axisCube b S, let r := euclideanDist x x'
                0 < r → r ≤ 1 →
                ‖HilbertVec.ofVec (g x - g x')‖ ≤
                  C * χ * (1 + euclideanDist x z) ^ (-(1 + (d : ℝ))) *
                    r * (1 + Real.log r⁻¹) := by
  obtain ⟨C, hC, hlocal⟩ := AnomalousScaling.Prelim.ShellLocal.exists_poissonGradient_local d
  obtain ⟨E, hE, henergy⟩ := AnomalousScaling.Prelim.ShellDet.exists_dirichletShellEnergy_bound d
  obtain ⟨P, hP, hpair⟩ := exists_shellWeight_pairing_bound d
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let J := max 1 C
  let B := C * (E * J ^ ((d : ℝ) / 2) + (d : ℝ))
  let D := C * (E * J ^ (1 + (d : ℝ) / 2) + (d : ℝ)) + 4 * J * B
  let K := 32 * (d : ℝ) ^ 2 + 2 * (d : ℝ) * C
  let H := 4 * (d : ℝ) * K + 4
  let L := (d : ℝ) * (d : ℝ) * P * C
  have hJ : 0 < J := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  let M (q : ℝ) := (B + D) * (1 + H) ^ q + L * (2 * K) ^ q
  have hM (q : ℝ) : 0 < M q := by dsimp only [M]; positivity
  let N := M d + M (1 + (d : ℝ))
  have hN : 0 < N := add_pos (hM _) (hM _)
  refine ⟨N, hN, ?_⟩
  intro b z S hS v G
  let W := axisCube b S
  let F : Vec d → Vec d := fun x i => (G i).toFun x
  let A : Vec d → Mat d := fun x i j => (G i).grad x j
  let χ := (eLpNormEssSup (fun x =>
    ‖HilbertVec.ofVec (F x)‖ + ‖matToHilbertOperator d (A x)‖) (volume.restrict W)).toReal
  change (∀ᵐ y ∂volume.restrict W, y ∉ AnomalousScaling.cube z 1 → F y = 0) → _
  intro hsupp heq
  have hχ : 0 ≤ χ := ENNReal.toReal_nonneg
  have hW := isOpenBoundedConvexDomain_axisCube b S
  let a := z - fun _ => 3 / 2
  have hcellEq : AnomalousScaling.cube z 1 = axisCube a 3 := shellCell_eq_axisCube z
  by_cases hn : (W ∩ AnomalousScaling.cube z 1).Nonempty
  swap
  · refine ⟨0, continuousOn_const, ?_, ?_⟩
    · symm
      apply shellGrad_eq_zero_of_zero_forcing
      rw [heq v]
      have hzero : (∫ y in W, vecDot (F y) (v.grad y)) = 0 := by
        calc
          _ = ∫ _y in W, (0 : ℝ) := by
            refine integral_congr_ae ?_
            filter_upwards [hsupp, ae_restrict_mem hW.isOpen.measurableSet] with y hy hyW
            rw [hy (fun hyA => hn ⟨y, hyW, hyA⟩), vecDot_zero_left]
          _ = _ := integral_zero _ _
      rw [hzero, neg_zero]
    · intro x hx
      have hvalue : 0 ≤ N * χ * (1 + euclideanDist x z) ^ (-(d : ℝ)) := by
        have := euclideanDist_nonneg x z
        positivity
      refine ⟨?_, ?_⟩
      · simpa only [Pi.zero_apply, show HilbertVec.ofVec (0 : Vec d) = 0 from rfl, norm_zero] using hvalue
      · intro x' hx' r hr hr₁
        have hlog := Real.log_nonneg ((one_le_inv₀ hr).2 hr₁)
        have := euclideanDist_nonneg x z
        simpa only [Pi.zero_apply, sub_self, show HilbertVec.ofVec (0 : Vec d) = 0 from rfl,
          norm_zero] using (show 0 ≤ N * χ * (1 + euclideanDist x z) ^ (-(1 + (d : ℝ))) *
            r * (1 + Real.log r⁻¹) by positivity)
  obtain ⟨y, hyW, hycell⟩ := hn
  obtain ⟨hFm, hsize⟩ := shellForcing_ae_le_size G
  change ∀ᵐ q ∂volume.restrict W, ‖HilbertVec.ofVec (F q)‖ ≤ χ ∧
    ∀ i j, |(G i).grad q j| ≤ χ at hsize
  obtain ⟨f, hf, hfbd, hfeq, hfzero⟩ :=
    shellForcing_scalarDivergence hW v G (hsize.mono fun _ h => h.2) heq
  let _ : IsFiniteMeasure (volume.restrict W) := hW.isFiniteMeasure_restrict_volume
  have hF₂ : MemVectorL2 W F := MemLp.of_bound hFm χ
    (hsize.mono fun x hx => (HilbertVec.norm_le_norm_ofVec (F x)).trans hx.1)
  have hFbd : ∀ᵐ q ∂volume.restrict W,
      ‖HilbertVec.ofVec (F q)‖ ≤ (axisCube a 3).indicator (fun _ => χ) q := by
    filter_upwards [hsize, hsupp] with q hq hz
    by_cases h : q ∈ axisCube a 3
    · rw [indicator_of_mem h]
      exact hq.1
    · rw [indicator_of_notMem h, hz (hcellEq ▸ h)]
      exact le_of_eq (norm_zero (E := HilbertVec d))
  have henergy' := henergy b a S hS v f F χ hχ hf hF₂ hfeq heq
    (hfbd.mono fun _ h => by simpa only [Real.norm_eq_abs] using h) hFbd
  obtain ⟨g, hgcont, hgae, hg⟩ :=
    hlocal b S hS v f ((d : ℝ) * χ) hf.aestronglyMeasurable hfbd hfeq
  obtain ⟨hval, hinc⟩ := shellUniform_of_local_energy hS hC hE.le hχ v g henergy'
    (fun p hp t ht hts => ⟨(hg p hp t ht hts).1, (hg p hp t ht hts).2.1⟩)
  refine ⟨g, hgcont, hgae, ?_⟩
  intro x hx
  set R := euclideanDist x z
  have hR : 0 ≤ R := euclideanDist_nonneg _ _
  have compareNear (q : ℝ) (hq : 0 ≤ q) (hRN : R ≤ H) (hMN : M q ≤ N) :
      (B + D) * χ ≤ N * χ * (1 + R) ^ (-q) := calc
    _ = ((B + D) * χ) * 1 := (mul_one _).symm
    _ ≤ ((B + D) * χ) * ((1 + H) ^ q * (1 + R) ^ (-q)) :=
      mul_le_mul_of_nonneg_left (shellDecay_near_factor hR hRN hq) (by positivity)
    _ = ((B + D) * (1 + H) ^ q) * χ * (1 + R) ^ (-q) := by ring
    _ ≤ _ := by
      have h := (le_add_of_nonneg_right (show 0 ≤ L * (2 * K) ^ q by positivity)).trans hMN
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hχ) (by positivity)
  have hMd : M d ≤ N := le_add_of_nonneg_right (hM _).le
  have hMd' : M (1 + (d : ℝ)) ≤ N := le_add_of_nonneg_left (hM _).le
  by_cases hRH : R ≤ H
  · refine ⟨?_, ?_⟩
    · exact (hval x hx).trans ((mul_le_mul_of_nonneg_left (min_le_left _ _)
        (by positivity : 0 ≤ B * χ)).trans (by
        rw [mul_one]
        exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hχ).trans
          (compareNear _ (by positivity) hRH hMd)))
    · intro x' hx' r hr hr₁
      have hr' := shellDist_eq_norm_sub x x'
      have hinc' := hinc x hx x' hx' (by rwa [← hr']) (by rwa [← hr'])
      rw [← hr'] at hinc'
      have hlog := Real.log_nonneg ((one_le_inv₀ hr).2 hr₁)
      exact hinc'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) hχ).trans
          (compareNear _ (by positivity) hRH hMd')) hr.le) (by positivity))
  have hlarge := lt_of_not_ge hRH
  have hKlower : 32 * (d : ℝ) ^ 2 ≤ K := le_add_of_nonneg_right (by positivity)
  have hKC : 2 * (d : ℝ) * C ≤ K := le_add_of_nonneg_left (by positivity)
  have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have hdSq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hd hd0
  have hKd : 32 * (d : ℝ) ≤ K := (mul_le_mul_of_nonneg_left hdSq (by norm_num)).trans hKlower
  have hRbig : 8 * (d : ℝ) ≤ R := by
    have hk2 : 2 ≤ K := by linarith only [hKd, hd]
    have hh := mul_le_mul_of_nonneg_left hk2 (show 0 ≤ 4 * (d : ℝ) by positivity)
    dsimp only [H] at hlarge
    nlinarith only [hh, hlarge]
  have hR₁ : 1 ≤ R := by linarith only [hd, hRbig]
  let t := R / K
  have ht : 0 < t := div_pos (zero_lt_one.trans_le hR₁) hK
  have htd : 4 * (d : ℝ) < t := (lt_div_iff₀ hK).2 (by dsimp only [H] at hlarge; linarith only [hlarge])
  have hyz := shellCell_dist hycell
  have hRS : R ≤ 2 * (d : ℝ) * S := by
    have hh := (euclideanDist_triangle x y z).trans
      (add_le_add (shellAxisCube_diameter hS.le hx hyW) hyz)
    linarith only [hh, hRbig]
  have htS : t ≤ C⁻¹ * S := by
    apply (div_le_iff₀ hK).2
    have hh := mul_le_mul_of_nonneg_left hKC (show 0 ≤ C⁻¹ * S by positivity)
    have hcancel : C⁻¹ * S * (2 * (d : ℝ) * C) = 2 * (d : ℝ) * S := by
      field_simp
    exact hRS.trans (hcancel ▸ hh)
  have htS' : 4 * (d : ℝ) * t ≤ S / 2 := by
    dsimp only [t]
    rw [← mul_div_assoc, div_le_iff₀ hK]
    have hh := mul_le_mul_of_nonneg_left hRS (show 0 ≤ 4 * (d : ℝ) by positivity)
    have hh' := mul_le_mul_of_nonneg_left hKlower (show 0 ≤ S / 2 by positivity)
    nlinarith only [hh, hh', mul_nonneg (show 0 ≤ (d : ℝ) ^ 2 by positivity) hS.le]
  have hcell : W ∩ axisCube a 3 ⊆ euclideanBall y t := by
    intro p hp
    have hh := shellAxisCube_diameter (by norm_num : (0 : ℝ) ≤ 3) hp.2 (hcellEq ▸ hycell)
    exact (mem_shellBall_iff ht.le).2 (hh.trans_lt (by linarith only [htd, hd]))
  let U := W ∩ euclideanClosedBall x 1
  have hxU : x ∈ U := ⟨hx, by simp [euclideanClosedBall]⟩
  have hsep (p : Vec d) (hp : p ∈ U) :
      Disjoint (euclideanBall p (2 * t)) (euclideanBall y (4 * (d : ℝ) * t)) := by
    have hpx : euclideanDist p x ≤ 1 := by
      have hh := hp.2
      change euclideanSqDist p x ≤ (1 : ℝ) ^ 2 at hh
      rw [euclideanSqDist_eq_euclideanDist_sq] at hh
      exact le_of_sq_le_sq hh zero_le_one
    have hpy := (euclideanDist_triangle x y z).trans
      (add_le_add ((euclideanDist_triangle x p y).trans
        (add_le_add (by rw [euclideanDist_comm]) le_rfl)) hyz)
    change R ≤ euclideanDist p x + euclideanDist p y + (d : ℝ) * (3 / 2) at hpy
    have hhalf : (2 + 4 * (d : ℝ)) * t ≤ R / 2 := by
      rw [show t = R / K from rfl, ← mul_div_assoc, div_le_iff₀ hK]
      have hkk : 2 * (2 + 4 * (d : ℝ)) ≤ K := by linarith only [hKd, hd]
      nlinarith only [mul_le_mul_of_nonneg_right hkk hR]
    refine Set.disjoint_left.2 fun q hqp hqy => ?_
    have h1 := (mem_shellBall_iff (by positivity : 0 ≤ 2 * t)).1 hqp
    have h2 := (mem_shellBall_iff (by positivity : 0 ≤ 4 * (d : ℝ) * t)).1 hqy
    have hh := euclideanDist_triangle p q y
    rw [euclideanDist_comm p q] at hh
    rw [add_mul] at hhalf
    linarith only [hpx, hpy, hhalf, hRbig, hd, h1, h2, hh]
  have hweight (p : Vec d) (hp : p ∈ U) := hpair b a S hS v F χ hχ hFbd heq
    p y hyW t ht htS' hcell (hsep p hp)
  have hvanish (p : Vec d) (hp : p ∈ U) :
      ∀ᵐ q ∂volume.restrict (W ∩ euclideanBall p (2 * t)), f q = 0 := by
    let V := W ∩ euclideanBall p (2 * t)
    have hV : IsOpen V := hW.isOpen.inter (isOpen_euclideanBall _ _)
    refine hfzero V hV inter_subset_left ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_left : V ⊆ W) hsupp,
      ae_restrict_mem hV.measurableSet] with q hq hqV
    have hnot : q ∉ AnomalousScaling.cube z 1 := fun hc => by
      have hh := (mem_shellBall_iff ht.le).1 (hcell ⟨hqV.1, hcellEq ▸ hc⟩)
      have hbb : q ∈ euclideanBall y (4 * (d : ℝ) * t) :=
        (mem_shellBall_iff (by positivity)).2 (hh.trans_le (by nlinarith only [hd, ht]))
      exact Set.disjoint_left.1 (hsep p hp) hqV.2 hbb
    exact fun i => congrFun (hq hnot) i
  have hrepr (p : Vec d) (hp : p ∈ U) :=
    (hg p hp.1 t ht htS).2.2 (hvanish p hp)
  have hcoord (p : Vec d) (hp : p ∈ U) (i : Fin d) :
      |g p i| ≤ P * C * χ * t ^ (-(d : ℝ)) := by
    obtain ⟨η, hm, hs, hn, hη⟩ := (hrepr p hp i).1
    rw [hη]
    refine (hweight p hp η hm hs).trans ?_
    refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_
    have hpow : t ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) = t ^ (-(d : ℝ)) := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    calc
      _ = P * C * χ * (t ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) := by ring
      _ = _ := by rw [hpow]
  have hderiv (p : Vec d) (hp : p ∈ U) (i : Fin d) :
      ‖fderiv ℝ (fun q => g q i) p‖ ≤
        (d : ℝ) * P * C * χ * t ^ (-(1 + (d : ℝ))) := by
    refine (norm_clm_le_sum_basisVec_apply _).trans ?_
    calc
      _ ≤ ∑ _j : Fin d, P * C * χ * t ^ (-(1 + (d : ℝ))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        obtain ⟨η, hm, hs, hn, hη⟩ := (hrepr p hp i).2.2 j
        rw [hη, Real.norm_eq_abs]
        refine (hweight p hp η hm hs).trans ?_
        refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_
        rw [show -(1 + (d : ℝ)) = -(d : ℝ) / 2 + (-1 - (d : ℝ) / 2) by ring,
          Real.rpow_add ht]
        ring
      _ = _ := by simp; ring
  have compareFar (q : ℝ) (hq : 0 ≤ q) (hMN : M q ≤ N) :
      L * χ * t ^ (-q) ≤ N * χ * (1 + R) ^ (-q) := calc
    _ ≤ L * χ * ((2 * K) ^ q * (1 + R) ^ (-q)) :=
      mul_le_mul_of_nonneg_left (shellDecay_far_factor hK hR₁ hq) (by positivity)
    _ = (L * (2 * K) ^ q) * χ * (1 + R) ^ (-q) := by ring
    _ ≤ _ := by
      have h := (le_add_of_nonneg_left (show 0 ≤ (B + D) * (1 + H) ^ q by positivity)).trans hMN
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hχ) (by positivity)
  refine ⟨?_, ?_⟩
  · refine ((HilbertVec.norm_ofVec_le_mul_norm _).trans ?_).trans (compareFar _ (by positivity) hMd)
    have hh : ‖g x‖ ≤ P * C * χ * t ^ (-(d : ℝ)) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
        simpa only [Real.norm_eq_abs] using hcoord x hxU i
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    dsimp only [L]
    calc
      _ = (d : ℝ) * (P * C * χ * t ^ (-(d : ℝ))) := rfl
      _ ≤ ((d : ℝ) * d) * (P * C * χ * t ^ (-(d : ℝ))) :=
        mul_le_mul_of_nonneg_right (by simpa only [pow_two] using hdSq) (by positivity)
      _ = _ := by ring
  · intro x' hx' r hr hr₁
    have hlog := Real.log_nonneg ((one_le_inv₀ hr).2 hr₁)
    have hx'U : x' ∈ U := ⟨hx', by
      change euclideanSqDist x' x ≤ (1 : ℝ) ^ 2
      rw [euclideanSqDist_eq_euclideanDist_sq, euclideanDist_comm]
      exact pow_le_pow_left₀ hr.le hr₁ _⟩
    have hUconv : Convex ℝ U := (convex_axisCube b S).inter (convex_euclideanClosedBall x 1)
    have hnormr : ‖x - x'‖ ≤ r :=
      (HilbertVec.norm_le_norm_ofVec _).trans_eq (shellDist_eq_norm_sub x x').symm
    have hcoord' : ‖g x - g x'‖ ≤
        (d : ℝ) * P * C * χ * t ^ (-(1 + (d : ℝ))) * r := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      exact (hUconv.norm_image_sub_le_of_norm_fderiv_le
        (fun p hp => (hrepr p hp i).2.1) (fun p hp => hderiv p hp i) hx'U hxU).trans
          (mul_le_mul_of_nonneg_left hnormr (by positivity))
    calc
      _ ≤ (d : ℝ) * ((d : ℝ) * P * C * χ * t ^ (-(1 + (d : ℝ))) * r) :=
        (HilbertVec.norm_ofVec_le_mul_norm _).trans (mul_le_mul_of_nonneg_left hcoord' (by positivity))
      _ = (L * χ * t ^ (-(1 + (d : ℝ)))) * r := by dsimp only [L]; ring
      _ ≤ (N * χ * (1 + R) ^ (-(1 + (d : ℝ)))) * r :=
        mul_le_mul_of_nonneg_right (compareFar _ (by positivity) hMd') hr.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith only [hlog])

end AnomalousScaling.Prelim.ShellDecay
