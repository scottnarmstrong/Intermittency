module

public import SpontaneousStochasticity.Endpoint.ScalarEndpoint
import SpontaneousStochasticity.Endpoint.ContinuousRepresentative
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Algebra.Order.Chebyshev

/-! # The matrix commutator at the critical generator-domain exponent -/

public section

namespace SpontaneousStochasticity.Endpoint

open Function MeasureTheory TemperedDistribution LineDeriv
open scoped ENNReal SchwartzMap Matrix.Norms.Elementwise

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Y" => EuclideanSpace ℂ (Fin d)
local notation "L²" => Lp (α := E) ℂ 2 volume
local notation "ι₂" => Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
local notation "B" => besselPotential E ℂ
local notation "e" i => EuclideanSpace.single (𝕜 := ℝ) i 1

private theorem euclidean_single_isometry (i : Fin d) :
    Isometry (fun z : ℂ => (PiLp.single 2 i z : Y)) :=
  Isometry.of_dist_eq (fun x y => PiLp.dist_single_same 2 (fun _ : Fin d => ℂ) i x y)

private theorem memLp_euclidean_single {f : E → ℂ} (hf : MemLp f 2 volume) (i : Fin d) :
    let F : E → Y := fun x => PiLp.single 2 i (f x)
    MemLp F 2 volume ∧ lpNorm F 2 volume = lpNorm f 2 volume := by
  intro F
  have hm : AEStronglyMeasurable F volume :=
    (euclidean_single_isometry i).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have he : eLpNorm F 2 volume = eLpNorm f 2 volume :=
    eLpNorm_congr_norm_ae hm hf.aestronglyMeasurable <|
      ae_of_all _ fun x => PiLp.norm_single 2 (fun _ : Fin d => ℂ) i (f x)
  have hF : MemLp F 2 volume := he.trans_lt hf
  exact ⟨hF, congrArg ENNReal.toReal he⟩

private theorem euclidean_eq_sum_single (v : Fin d → ℂ) :
    (WithLp.toLp 2 v : Y) = ∑ i, PiLp.single 2 i (v i) := by
  apply WithLp.ofLp_injective
  rw [WithLp.ofLp_sum]
  funext i
  simp [Finset.sum_apply, PiLp.ofLp_single, Pi.single_apply]

private theorem lpNorm_finite_pointwise_sum_le {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z]
    {f : ι → E → Z} (hf : ∀ i, MemLp (f i) 2 volume) :
    lpNorm (fun x => ∑ i, f i x) 2 volume ≤ ∑ i, lpNorm (f i) 2 volume := by
  have heq : (fun x => ∑ i, f i x) = ∑ i, f i := by
    funext x
    rw [Finset.sum_apply]
  rw [heq]
  exact lpNorm_sum_le (fun i _ => hf i) (by norm_num)

private theorem lpNorm_euclidean_le {f : Fin d → E → ℂ} (hf : ∀ i, MemLp (f i) 2 volume) :
    MemLp (fun x => WithLp.toLp 2 (fun i => f i x) : E → Y) 2 volume ∧
      lpNorm (fun x => WithLp.toLp 2 (fun i => f i x) : E → Y) 2 volume ≤
        ∑ i, lpNorm (f i) 2 volume := by
  let F (i : Fin d) : E → Y := fun x => PiLp.single 2 i (f i x)
  have heq : (fun x => WithLp.toLp 2 (fun i => f i x) : E → Y) = fun x => ∑ i, F i x := by
    funext x
    exact euclidean_eq_sum_single (fun i => f i x)
  have hF (i : Fin d) := memLp_euclidean_single (hf i) i
  rw [heq]
  refine ⟨memLp_finsetSum _ (fun i _ => (hF i).1), (lpNorm_finite_pointwise_sum_le
    (f := F) (fun i => (hF i).1)).trans_eq ?_⟩
  exact Finset.sum_congr rfl fun i _ => (hF i).2

private theorem summable_finset_family {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) : Summable (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self _ _)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Matrix version of the critical commutator lemma for a continuous
representative of the bounded stream. The local flux uses the negative
Sobolev product in each entry, and the smoothed vector commutator is
`SₙJ - κ′ ∇Sₙu`. -/
theorem exists_matrix_endpoint_commutator_sum {gamma : ℝ} (hγ : 0 < gamma) (hγ' : gamma ≤ 1)
    (κ : E → Matrix (Fin d) (Fin d) ℝ) (hκ : Continuous κ) (A M : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hbound : ∀ x, ‖κ x‖ ≤ M)
    (hmod : ∀ l x y, ‖x - y‖ ≤ (2 : ℝ)⁻¹ ^ l → ‖κ x - κ y‖ ≤ A * endpointModulus gamma l)
    (u : L²) (hu : MemLogarithmicEndpoint gamma u) :
    let θ := 3 * gamma / 4
    ∃ (T : Fin d → Fin d → (L² →L[ℂ] L²))
      (J : Fin d → Fin d → 𝓢'(E, ℂ)) (z : Fin d → Fin d → L²),
      (∀ i j,
        B (-θ) (lineDerivOp (e j) (ι₂ u)) = ι₂ (z i j) ∧
        (∀ (f t g x : L²), B θ (ι₂ f) = ι₂ t →
          (∀ᵐ y ∂volume, g y = κ y i j • f y) → B θ (ι₂ g) = ι₂ x → T i j t = x) ∧
        B (-θ) (J i j) = ι₂ (ContinuousLinearMap.adjoint (T i j) (z i j))) ∧
      let g := fun (n : ℕ) (x : E) (i : Fin d) =>
        fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x (e i)
      let F := fun (n : ℕ) (x : E) => (WithLp.toLp 2 fun i =>
        dyadicSmoothDistribution n (∑ j, J i j) x -
          ∑ j, κ x i j • g n x j : Y)
      let G := fun (n : ℕ) (x : E) => (WithLp.toLp 2 (g n x) : Y)
      (∀ n, MemLp (F n) 2 volume ∧ MemLp (G n) 2 volume) ∧
      Summable (fun n : ℕ => lpNorm (F n) 2 volume * lpNorm (G n) 2 volume / (1 + (n : ℝ))) := by
  have hentry (i j : Fin d) := exists_scalar_endpoint_commutator_sum hγ hγ'
    (fun x => κ x i j) (hκ.matrix_elem i j) A M hA hM
    (fun x => Matrix.norm_entry_le_entrywise_sup_norm (κ x) |>.trans (hbound x))
    (fun l x y hxy =>
      (show ‖κ x i j - κ y i j‖ = ‖(κ x - κ y) i j‖ from rfl).trans_le
        ((Matrix.norm_entry_le_entrywise_sup_norm (κ x - κ y)).trans (hmod l x y hxy)))
    u hu (e j)
  choose T J z hz hT hJ hF hg using hentry
  refine ⟨T, J, z, fun i j => ⟨hz i j, hT i j, hJ i j⟩, ?_⟩
  let g (n : ℕ) (i : Fin d) (x : E) := fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x (e i)
  let F (n : ℕ) (i j : Fin d) (x : E) :=
    dyadicSmoothDistribution n (J i j) x - κ x i j • g n j x
  let G (n : ℕ) (x : E) : Y := WithLp.toLp 2 fun i => g n i x
  let K (n : ℕ) (x : E) : Y := WithLp.toLp 2 fun i => ∑ j, F n i j x
  have hgL (n : ℕ) (i : Fin d) : MemLp (g n i) 2 volume := (hg i i (e i)).1 n
  have hKL (n : ℕ) (i : Fin d) :
      MemLp (fun x => ∑ j, F n i j x) 2 volume :=
    memLp_finsetSum _ (fun j _ => hF i j n)
  have hK (n : ℕ) : MemLp (K n) 2 volume ∧
      lpNorm (K n) 2 volume ≤ ∑ i, ∑ j, lpNorm (F n i j) 2 volume := by
    obtain ⟨hk, hkl⟩ := lpNorm_euclidean_le (hKL n)
    exact ⟨hk, hkl.trans (Finset.sum_le_sum fun i _ => by
      exact lpNorm_finite_pointwise_sum_le (fun j => hF i j n))⟩
  have hG (n : ℕ) : MemLp (G n) 2 volume ∧ lpNorm (G n) 2 volume ≤ ∑ i, lpNorm (g n i) 2 volume :=
    lpNorm_euclidean_le (hgL n)
  have heq (n : ℕ) : (fun x => (WithLp.toLp 2 fun i =>
      dyadicSmoothDistribution n (∑ j, J i j) x - ∑ j, κ x i j • g n j x : Y)) = K n := by
    funext x
    ext i
    change (∑ j, J i j) (dyadicMollifierTest n x) - ∑ j, κ x i j • g n j x =
      ∑ j, (J i j (dyadicMollifierTest n x) - κ x i j • g n j x)
    rw [sum_apply, ← Finset.sum_sub_distrib]
  let K' (n : ℕ) (x : E) : Y := WithLp.toLp 2 fun i =>
    dyadicSmoothDistribution n (∑ j, J i j) x - ∑ j, κ x i j • g n j x
  change (∀ n, MemLp (K' n) 2 volume ∧ MemLp (G n) 2 volume) ∧
    Summable (fun n => lpNorm (K' n) 2 volume * lpNorm (G n) 2 volume / (1 + (n : ℝ)))
  have hKK : K' = K := funext heq
  rw [hKK]
  refine ⟨fun n => ⟨(hK n).1, (hG n).1⟩, ?_⟩
  have hS (i j k : Fin d) : Summable (fun n : ℕ =>
      lpNorm (F n i j) 2 volume * lpNorm (g n k) 2 volume / (1 + (n : ℝ))) := by
    simpa only [← toReal_eLpNorm] using (hg i j (e k)).2
  have hsum : Summable (fun n : ℕ => ∑ i, ∑ j, ∑ k,
      lpNorm (F n i j) 2 volume * lpNorm (g n k) 2 volume / (1 + (n : ℝ))) := by
    exact summable_finset_family _ _ (fun i _ => summable_finset_family _ _ (fun j _ =>
      summable_finset_family _ _ (fun k _ => hS i j k)))
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hsum
  · exact div_nonneg (mul_nonneg lpNorm_nonneg lpNorm_nonneg) (by positivity)
  · simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (hK n).2 (hG n).2 lpNorm_nonneg (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => lpNorm_nonneg)) (by positivity)

/-- Commutators at the critical exponent, with the essential translation
modulus and the logarithmically weakened Fourier hypothesis of §10.
The representative is fixed before the input density. -/
theorem exists_endpoint_commutator_sum {gamma : ℝ} (hγ : 0 < gamma) (hγ' : gamma ≤ 1)
    (κ : E → Matrix (Fin d) (Fin d) ℝ) (hκ : Measurable κ) (A M : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hbound : ∀ᵐ x ∂volume, ‖κ x‖ ≤ M)
    (hmod : ∀ l y, ‖y‖ ≤ (2 : ℝ)⁻¹ ^ l →
      ∀ᵐ x ∂volume, ‖κ (x - y) - κ x‖ ≤ A * endpointModulus gamma l) :
    ∃ b : E → Matrix (Fin d) (Fin d) ℝ, b =ᵐ[volume] κ ∧ Continuous b ∧
      ∀ (u : L²), MemLogarithmicEndpoint gamma u →
        let θ := 3 * gamma / 4
        ∃ (T : Fin d → Fin d → (L² →L[ℂ] L²))
          (J : Fin d → Fin d → 𝓢'(E, ℂ)) (z : Fin d → Fin d → L²),
          (∀ i j,
            B (-θ) (lineDerivOp (e j) (ι₂ u)) = ι₂ (z i j) ∧
            (∀ (f t g x : L²), B θ (ι₂ f) = ι₂ t →
              (∀ᵐ y ∂volume, g y = κ y i j • f y) → B θ (ι₂ g) = ι₂ x → T i j t = x) ∧
            B (-θ) (J i j) = ι₂ (ContinuousLinearMap.adjoint (T i j) (z i j))) ∧
          let g := fun (n : ℕ) (x : E) (i : Fin d) =>
            fderiv ℝ (dyadicSmooth n (u : E → ℂ)) x (e i)
          let F := fun (n : ℕ) (x : E) => (WithLp.toLp 2 fun i =>
            dyadicSmoothDistribution n (∑ j, J i j) x -
              ∑ j, b x i j • g n x j : Y)
          let G := fun (n : ℕ) (x : E) => (WithLp.toLp 2 (g n x) : Y)
          (∀ n, MemLp (F n) 2 volume ∧ MemLp (G n) 2 volume) ∧
          Summable (fun n : ℕ => lpNorm (F n) 2 volume * lpNorm (G n) 2 volume / (1 + (n : ℝ))) := by
  let k : E → Fin d → Fin d → ℝ := fun x i j => κ x i j
  have hk : Measurable k := hκ
  obtain ⟨b, hb, hbEq, hbB, hbMod⟩ :=
    exists_continuous_representative_of_dyadic_ae hγ k hk A M hA hbound hmod
  refine ⟨b, hbEq, hb, fun u hu => ?_⟩
  obtain ⟨T, J, z, hJ, hsum⟩ := exists_matrix_endpoint_commutator_sum hγ hγ'
    b hb A M hA hM hbB hbMod u hu
  refine ⟨T, J, z, fun i j => ?_, hsum⟩
  obtain ⟨hz, hT, hJ⟩ := hJ i j
  refine ⟨hz, fun f t g x hf hg hx => hT f t g x hf ?_ hx, hJ⟩
  filter_upwards [hg, hbEq] with y hy hby
  rwa [hby]

private theorem summable_sq_weight_sum {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ)
    (hf : ∀ i, Summable (fun n => f i n ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ)))) :
    Summable (fun n => (∑ i, f i n) ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ))) := by
  have H := (summable_finset_family Finset.univ _ (fun i _ => hf i)).mul_left (Fintype.card ι : ℝ)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) H
  rw [← Finset.sum_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simpa only [Finset.card_univ] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => f i n)

/-- The square-sum estimate with the Euclidean gradient norms of (10-currents.tex:436). -/
theorem dyadic_piece_square_sum {gamma : ℝ} (hγ : 0 < gamma) (hγ' : gamma ≤ 2)
    (u : L²) (hu : MemLogarithmicEndpoint gamma u) :
    let S := fun n : ℕ => dyadicSmooth n (u : E → ℂ)
    let w := fun n : ℕ => if n = 0 then S 0 else fun x => S n x - S (n - 1) x
    let grad := fun (f : E → ℂ) (x : E) => (WithLp.toLp 2 fun i => fderiv ℝ f x (e i) : Y)
    let a := fun n : ℕ => (2 : ℝ) ^ ((1 - gamma / 2) * (n : ℝ)) *
      (lpNorm (w n) 2 volume + (2 : ℝ)⁻¹ ^ n * lpNorm (grad (w n)) 2 volume)
    let c := fun n : ℕ => (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * lpNorm (grad (S n)) 2 volume
    (∀ n, MemLp (w n) 2 volume ∧ MemLp (grad (w n)) 2 volume ∧ MemLp (grad (S n)) 2 volume) ∧
    Summable (fun n => (a n ^ (2 : ℕ) + c n ^ (2 : ℕ)) / Real.sqrt (1 + (n : ℝ))) := by
  let S := fun n : ℕ => dyadicSmooth n (u : E → ℂ)
  let w := fun n : ℕ => if n = 0 then S 0 else fun x => S n x - S (n - 1) x
  let g (m : E) (n : ℕ) (x : E) := fderiv ℝ (w n) x m
  let G (m : E) (n : ℕ) (x : E) := fderiv ℝ (S n) x m
  have hS (n : ℕ) : ContDiff ℝ 1 (S n) :=
    (contDiff_dyadicSmooth_of_locallyIntegrable n
      ((Lp.memLp u).locallyIntegrable (by norm_num))).of_le (by simp)
  have hdir (m : E) :
      (∀ n, MemLp (w n) 2 volume ∧ MemLp (g m n) 2 volume ∧ MemLp (G m n) 2 volume) ∧
      Summable (fun n : ℕ =>
        (((2 : ℝ) ^ ((1 - gamma / 2) * (n : ℝ)) *
          (lpNorm (w n) 2 volume + (2 : ℝ)⁻¹ ^ n * lpNorm (g m n) 2 volume)) ^ (2 : ℕ) +
          ((2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * lpNorm (G m n) 2 volume) ^ (2 : ℕ)) /
          Real.sqrt (1 + (n : ℝ))) := by
    obtain ⟨U, V, hU, hV, hs⟩ := exists_dyadic_piece_square_sum hγ hγ' u hu m
    let U' (n : ℕ) := if n = 0 then U 0 else U n - U (n - 1)
    let V' (n : ℕ) := if n = 0 then V 0 else V n - V (n - 1)
    have hU' (n : ℕ) : (U' n : E → ℂ) =ᵐ[volume] w n := by
      unfold U' w
      split
      · exact hU _
      · exact (Lp.coeFn_sub _ _).trans ((hU _).sub (hU _))
    have hV' (n : ℕ) : (V' n : E → ℂ) =ᵐ[volume] g m n := by
      by_cases hn : n = 0
      · subst n
        simp only [V', ite_eq_left rfl, g, w]
        exact hV 0
      · unfold V'
        rw [ite_eq_right hn]
        filter_upwards [Lp.coeFn_sub (V n) (V (n - 1)), hV n, hV (n - 1)] with x h₁ h₂ h₃
        rw [h₁, Pi.sub_apply, h₂, h₃]
        unfold g w
        rw [ite_eq_right hn]
        change _ = fderiv ℝ (S n - S (n - 1)) x m
        rw [fderiv_sub ((hS n).differentiable one_ne_zero x)
          ((hS (n - 1)).differentiable one_ne_zero x), sub_apply]
    have hn (f : E → ℂ) (v : L²) (hv : (v : E → ℂ) =ᵐ[volume] f) :
        lpNorm f 2 volume = ‖v‖ := by rw [← toReal_eLpNorm, ← eLpNorm_congr_ae hv, Lp.norm_def]
    refine ⟨fun n => ⟨MemLp.ae_eq (hU' n) (Lp.memLp _), MemLp.ae_eq (hV' n) (Lp.memLp _),
      MemLp.ae_eq (hV n) (Lp.memLp _)⟩, ?_⟩
    convert hs using 1
    funext n
    rw [hn _ _ (hU' n), hn _ _ (hV' n), hn _ _ (hV n)]
  let fa (i : Option (Fin d)) (n : ℕ) := (2 : ℝ) ^ ((1 - gamma / 2) * (n : ℝ)) *
    (lpNorm (w n) 2 volume + (2 : ℝ)⁻¹ ^ n *
      lpNorm (g (i.elim 0 (fun j => e j)) n) 2 volume)
  let fc (i : Fin d) (n : ℕ) := (2 : ℝ) ^ (-gamma * (n : ℝ) / 2) * lpNorm (G (e i) n) 2 volume
  have hfa (i : Option (Fin d)) : Summable (fun n => fa i n ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (hdir (i.elim 0 (fun j => e j))).2
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (Real.sqrt_nonneg _)
  have hfc (i : Fin d) : Summable (fun n => fc i n ^ (2 : ℕ) / Real.sqrt (1 + (n : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hdir (e i)).2
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (Real.sqrt_nonneg _)
  let gV (f : E → ℂ) (x : E) : Y := WithLp.toLp 2 fun i => fderiv ℝ f x (e i)
  have hgv (n : ℕ) := lpNorm_euclidean_le (fun i => (hdir (e i)).1 n |>.2.1)
  have hGV (n : ℕ) := lpNorm_euclidean_le (fun i => (hdir (e i)).1 n |>.2.2)
  refine ⟨fun n => ⟨(hdir 0).1 n |>.1, (hgv n).1, (hGV n).1⟩, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((summable_sq_weight_sum fa hfa).add (summable_sq_weight_sum fc hfc))
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply add_le_add
  · let Q := (2 : ℝ) ^ ((1 - gamma / 2) * (n : ℝ))
    let r := (2 : ℝ)⁻¹ ^ n
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hr : 0 ≤ r := by dsimp [r]; positivity
    change (Q * (lpNorm (w n) 2 volume + r * lpNorm (gV (w n)) 2 volume)) ^ 2 ≤ _
    apply pow_le_pow_left₀ (mul_nonneg hQ (add_nonneg lpNorm_nonneg (mul_nonneg hr lpNorm_nonneg))) _ 2
    rw [Fintype.sum_option]
    have h₀ : Q * lpNorm (w n) 2 volume ≤ fa none n :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hr lpNorm_nonneg)) hQ
    have h₁ : Q * (r * ∑ i : Fin d, lpNorm (g (e i) n) 2 volume) ≤ ∑ i, fa (some i) n := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left lpNorm_nonneg) hQ
    calc
      _ ≤ Q * (lpNorm (w n) 2 volume + r * ∑ i : Fin d, lpNorm (g (e i) n) 2 volume) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left (hgv n).2 hr) _) hQ
      _ = Q * lpNorm (w n) 2 volume + Q * (r * ∑ i : Fin d, lpNorm (g (e i) n) 2 volume) :=
        mul_add _ _ _
      _ ≤ _ := add_le_add h₀ h₁
  · let Q := (2 : ℝ) ^ (-gamma * (n : ℝ) / 2)
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    change (Q * lpNorm (gV (S n)) 2 volume) ^ 2 ≤ (∑ i, Q * lpNorm (G (e i) n) 2 volume) ^ 2
    apply pow_le_pow_left₀ (mul_nonneg hQ lpNorm_nonneg) _ 2
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hGV n).2 hQ

end SpontaneousStochasticity.Endpoint
