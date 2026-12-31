module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Common.Euler.L2.Energy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # The second-order remainder of one refined Euler step -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.EulerL2

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Λ : ℝ≥0} {C₀ : ℝ} {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The bound on the squared Frobenius energy per unit time. -/
@[expose] noncomputable def varianceRate (d : ℕ) (C₀ : ℝ) : ℝ := (d : ℝ) ^ 2 * max C₀ 0

/-- The variance rate is nonnegative, including when there are no matrix entries. -/
theorem varianceRate_nonneg : 0 ≤ varianceRate d C₀ :=
  mul_nonneg (sq_nonneg _) (le_max_right _ _)

/-- The energy of an increment is bounded by the variance rate times its duration. -/
theorem energy_increment_le (h : IsEulerDriver P Λ C₀ B Sig) {a b : ℝ≥0}
    (hab : a ≤ b) (hb : b ≤ Λ) :
    energy P (fun ω => B b ω - B a ω) ≤ varianceRate d C₀ * ((b : ℝ) - a) := by
  rw [energy_eq_sum (fun i j => h.memLp_increment (hab.trans hb) hb i j ENNReal.ofNat_ne_top)]
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, max C₀ 0 * ((b : ℝ) - a) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simpa only [pow_two] using (le_abs_self _).trans
        ((h.abs_integral_increment_mul_le hab hb i j i j).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (sub_nonneg.2 (NNReal.coe_le_coe.2 hab))))
    _ = _ := by simp [varianceRate]; ring

/-- Independence transfers from a driver's past and future to measurable functions of them. -/
theorem indepFun_of_future_past (h : IsEulerDriver P Λ C₀ B Sig) {a : ℝ≥0} (ha : a ≤ Λ)
    {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {X : Ω → E} {Y : Ω → F}
    (hX : Measurable[MeasurableSpace.comap (fun ω (v : Set.Icc a Λ) => B v ω - B a ω)
      inferInstance] X)
    (hY : Measurable[MeasurableSpace.comap (fun ω (u : Set.Iic a) => B u ω - B 0 ω)
      inferInstance] Y) : IndepFun X Y P := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (h.indepFun_past_future ha).symm hX.comap_le) hY.comap_le

omit [MeasurableSpace Ω] in
/-- Entrywise measurability for random matrices is preserved by subtraction. -/
theorem euler_measurable_sub {m : MeasurableSpace Ω}
    {X Y : Ω → Matrix (Fin d) (Fin d) ℝ} (hX : Measurable[m] X) (hY : Measurable[m] Y) :
    Measurable[m] (fun ω => X ω - Y ω) := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) := inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  exact hX.fun_sub hY

omit [MeasurableSpace Ω] in
/-- A later increment is measurable for the driver's future at its left endpoint. -/
theorem measurable_increment_future {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ Λ) :
    Measurable[MeasurableSpace.comap (fun ω (v : Set.Icc a Λ) => B v ω - B a ω) inferInstance]
      (fun ω => B b ω - B a ω) :=
  (measurable_pi_apply (⟨b, hab, hb⟩ : Set.Icc a Λ)).comp
    (comap_measurable fun ω (v : Set.Icc a Λ) => B v ω - B a ω)

omit [MeasurableSpace Ω] in
private theorem measurable_increment_past {a b s : ℝ≥0} (ha : a ≤ s) (hb : b ≤ s) :
    Measurable[MeasurableSpace.comap (fun ω (u : Set.Iic s) => B u ω - B 0 ω) inferInstance]
      (fun ω => B b ω - B a ω) := by
  have hp (t : Set.Iic s) := (measurable_pi_apply t).comp
    (comap_measurable fun ω (u : Set.Iic s) => B u ω - B 0 ω)
  simpa only [Function.comp_apply, sub_sub_sub_cancel_right] using
    euler_measurable_sub (hp ⟨b, hb⟩) (hp ⟨a, ha⟩)

omit [MeasurableSpace Ω] in
private theorem shifted_product_eq (a : ℝ≥0) (π : List ℝ≥0) :
    eulerProd (fun s => B (a + s)) π = eulerProd B (π.map (a + ·)) := by
  funext ω
  rw [eulerProd_map_add]
  refine eulerProd_congr (B := fun s => B (a + s))
    (B' := fun t ω => B (a + t) ω - B a ω) fun _ _ => ?_
  exact (sub_sub_sub_cancel_right _ _ _).symm

omit [MeasurableSpace Ω] in
private theorem measurable_shifted_product_past {a t : ℝ≥0}
    {π : List ℝ≥0} (hπ : IsPartition t π) :
    Measurable[MeasurableSpace.comap
      (fun ω (u : Set.Iic (a + t)) => B u ω - B 0 ω) inferInstance]
      (eulerProd (fun s => B (a + s)) π) := by
  rw [shifted_product_eq]
  exact measurable_eulerProd_past fun s hs => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
    exact add_le_add_right (hπ.le_of_mem hu) a

omit [MeasurableSpace Ω] in
/-- The product over a translated partition is measurable for the future from its start. -/
theorem measurable_shifted_product_future {a t : ℝ≥0}
    {π : List ℝ≥0} (hπ : IsPartition t π) (ht : a + t ≤ Λ) :
    Measurable[MeasurableSpace.comap
      (fun ω (v : Set.Icc a Λ) => B v ω - B a ω) inferInstance]
      (eulerProd (fun s => B (a + s)) π) := by
  rw [shifted_product_eq]
  exact measurable_eulerProd_future fun s hs => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs
    exact ⟨by simp, (add_le_add_right (hπ.le_of_mem hu) a).trans ht⟩

private theorem exp_add_step (x y : ℝ) :
    Real.exp x + y * Real.exp x ≤ Real.exp (x + y) := by
  rw [Real.exp_add, ← one_add_mul, mul_comm (1 + y)]
  exact mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp y) (Real.exp_nonneg x)

private theorem exp_sub_one_le (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  nlinarith only [h]

private theorem energy_update {U X Y : Ω → Matrix (Fin d) (Fin d) ℝ} [IsProbabilityMeasure P]
    (h : IndepFun U (fun ω => (X ω, Y ω)) P)
    (hU : ∀ i j, MemLp (fun ω => U ω i j) 2 P)
    (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P)
    (hY : ∀ i j, MemLp (fun ω => Y ω i j) 2 P)
    (hmean : ∀ i j, ∫ ω, U ω i j ∂P = 0) :
    (∀ i j, MemLp (fun ω => (X ω + U ω * Y ω) i j) 2 P) ∧
      energy P (fun ω => X ω + U ω * Y ω) ≤ energy P X + energy P U * energy P Y := by
  have hUY : IndepFun U Y P := h.comp measurable_id measurable_snd
  exact ⟨fun i j => (hX i j).add (memLp_indep_mul hUY hU hY i j),
    energy_add_indep_mul_le h hU hX hY hmean⟩

/-- On a translated partition the energy grows exponentially in elapsed time, and the
centred remainder beyond the linear increment has energy quadratic in elapsed time. -/
theorem block_estimates [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig)
    {a t : ℝ≥0} {π : List ℝ≥0} (ha : a + t ≤ Λ) (hπ : IsPartition t π) :
    let Q := eulerProd (fun u => B (a + u)) π
    let R := fun ω => Q ω - 1 - (B (a + t) ω - B a ω)
    let k := varianceRate d C₀
    (∀ i j, MemLp (fun ω => Q ω i j) 2 P) ∧
      energy P Q ≤ d * Real.exp (k * t) ∧
      energy P (fun ω => Q ω - 1) ≤ d * (Real.exp (k * t) - 1) ∧
      (∀ i j, ∫ ω, R ω i j ∂P = 0) ∧
      energy P R ≤ (d * k ^ 2 * Real.exp (k * Λ)) * (t : ℝ) ^ 2 := by
  let k := varianceRate d C₀
  have hk : 0 ≤ k := varianceRate_nonneg
  revert ha
  refine IsPartition.induction ?_ ?_ hπ
  · intro _
    simp [energy, frobNorm, frob, memLp_const]
  · intro s t π hπ hst ih ha
    let Q := eulerProd (fun u => B (a + u)) π
    let V := fun ω => Q ω - 1
    let R := fun ω => V ω - (B (a + s) ω - B a ω)
    let U := fun ω => B (a + t) ω - B (a + s) ω
    have hst' : a + s ≤ a + t := add_le_add_right hst.le a
    have hs := hst'.trans ha
    obtain ⟨hQ, hEQ, hEV, hRmean, hER⟩ := ih hs
    change (∀ i j, MemLp (fun ω => Q ω i j) 2 P) at hQ
    change energy P Q ≤ d * Real.exp (k * s) at hEQ
    change energy P V ≤ d * (Real.exp (k * s) - 1) at hEV
    change (∀ i j, ∫ ω, R ω i j ∂P = 0) at hRmean
    change energy P R ≤ (d * k ^ 2 * Real.exp (k * Λ)) * (s : ℝ) ^ 2 at hER
    have hU (i j : Fin d) : MemLp (fun ω => U ω i j) 2 P :=
      h.memLp_increment hs ha i j ENNReal.ofNat_ne_top
    have hUmean (i j : Fin d) : ∫ ω, U ω i j ∂P = 0 := h.integral_increment hs ha i j
    have hV (i j : Fin d) : MemLp (fun ω => V ω i j) 2 P := (hQ i j).sub (memLp_const _)
    have hR (i j : Fin d) : MemLp (fun ω => R ω i j) 2 P :=
      (hV i j).sub (h.memLp_increment (le_trans (by simp) hs) hs i j ENNReal.ofNat_ne_top)
    have hmQ := measurable_shifted_product_past (B := B) (a := a) hπ
    have hmV := euler_measurable_sub hmQ (measurable_const (a := 1))
    have hmR := euler_measurable_sub hmV
      (measurable_increment_past (B := B) (show a ≤ a + s from by simp) le_rfl)
    have hinds {E : Type} [MeasurableSpace E] {Y : Ω → E}
        (hmY : Measurable[MeasurableSpace.comap
          (fun ω (u : Set.Iic (a + s)) => B u ω - B 0 ω) inferInstance] Y) :
        IndepFun U Y P :=
      indepFun_of_future_past h hs (measurable_increment_future hst' ha) hmY
    have hstepQ := energy_update (hinds (hmQ.prodMk hmQ)) hU hQ hQ hUmean
    have hstepV := energy_update (hinds (hmV.prodMk hmQ)) hU hV hQ hUmean
    have hstepR := energy_update (hinds (hmR.prodMk hmV)) hU hR hV hUmean
    have hQnext : eulerProd (fun u => B (a + u)) (π ++ [t]) =
        fun ω => Q ω + U ω * Q ω := by
      funext ω
      rw [eulerProd_concat _ hπ.2.1, add_mul, one_mul]
    have hVnext (ω : Ω) : Q ω + U ω * Q ω - 1 = V ω + U ω * Q ω := by
      simp only [V]; abel
    have hRnext (ω : Ω) : V ω + U ω * Q ω - (B (a + t) ω - B a ω) =
        R ω + U ω * V ω := by
      simp only [R, V, U, mul_sub, mul_one]
      abel
    have hδ : 0 ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst.le)
    have hEU : energy P U ≤ k * ((t : ℝ) - s) := by
      simpa only [k, NNReal.coe_add, add_sub_add_left_eq_sub] using energy_increment_le h hst' ha
    have hExp : Real.exp (k * s) + (k * ((t : ℝ) - s)) * Real.exp (k * s) ≤
        Real.exp (k * t) := by
      convert exp_add_step (k * s) (k * ((t : ℝ) - s)) using 2
      ring
    have hqterm := mul_le_mul hEU hEQ (energy_nonneg _) (mul_nonneg hk hδ)
    have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    have hexpΛ : Real.exp (k * s) ≤ Real.exp (k * Λ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.2 ((show s ≤ a + s from by simp).trans hs)) hk)
    have hvbound : energy P V ≤ d * (k * s * Real.exp (k * Λ)) :=
      hEV.trans (mul_le_mul_of_nonneg_left
        ((exp_sub_one_le _).trans (mul_le_mul_of_nonneg_left hexpΛ (mul_nonneg hk s.coe_nonneg))) hd)
    have hrterm := mul_le_mul hEU hvbound (energy_nonneg _) (mul_nonneg hk hδ)
    simp only [hQnext, hVnext, hRnext]
    refine ⟨hstepQ.1, hstepQ.2.trans ?_, hstepV.2.trans ?_, ?_, hstepR.2.trans ?_⟩
    · nlinarith only [hEQ, hqterm, mul_le_mul_of_nonneg_left hExp hd]
    · nlinarith only [hEV, hqterm, mul_le_mul_of_nonneg_left hExp hd]
    · intro i j
      have hUV := integral_entry_indep_mul_eq_zero (hinds hmV) hU hV hUmean i j
      simp only [Matrix.add_apply]
      rw [integral_add ((hR i j).integrable one_le_two)
        ((memLp_indep_mul (hinds hmV) hU hV i j).integrable one_le_two), hRmean, hUV, add_zero]
    · have hpoly : (s : ℝ)^2 + ((t : ℝ) - s) * s ≤ (t : ℝ)^2 := by
        nlinarith only [mul_nonneg hδ t.coe_nonneg]
      nlinarith only [hER, hrterm,
        mul_le_mul_of_nonneg_left hpoly
          (mul_nonneg (mul_nonneg hd (sq_nonneg k)) (Real.exp_nonneg (k * Λ)))]


/-- The only strictly increasing partition of the degenerate interval is the singleton. -/
theorem partition_zero_eq {π : List ℝ≥0} (hπ : IsPartition 0 π) : π = [0] := by
  rw [hπ.eq_zero_cons]
  cases htail : π.tail with
  | nil => rfl
  | cons t l =>
    have hp : π = 0 :: t :: l := hπ.eq_zero_cons.trans (congrArg (List.cons 0) htail)
    have ht : t ∈ π := by simp [hp]
    have hn : 0 < t := by
      have hh := hπ.2.2
      rw [hp, List.pairwise_cons] at hh
      exact hh.1 t (by simp)
    exact (hn.not_ge (hπ.le_of_mem ht)).elim

end MatrixChaos.EulerL2
