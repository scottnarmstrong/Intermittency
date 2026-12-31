module

public import IntermittentField.Genealogy.Split.Start.Ending
public import IntermittentField.Genealogy.Split.Start.Event
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.IndepN
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Descent.Tile
import IntermittentField.Genealogy.Split.Start.Class
import IntermittentField.Genealogy.Split.Start.Geom
import IntermittentField.Limits.Convergence.MatSpace
import Mathlib.Probability.Independence.Integration

/-! # The product identity (e.gen.product) (Step 4 of Lemma 9.2, `06:86-87`)

For a starting point `u` of the event 𝓔 (`gnsplitClassEvent`), the cubes `W_𝔠 = z_𝔠 + □_t` of different classes are
at distances at least `√d 3^t` (finite range, `gndesc_iIndepFun_cubeMatrix`), `𝔹̃_i = 𝔹_{W_𝔠,Q_i}`, and the tuple of the
class `𝔠` has the law `π^𝔠_{Y_𝔠}` (stationarity), `Y_𝔠 = x_{i_𝔠} - z_𝔠` (`gnsplitY`). The classes are the fibres of
`cl : Fin k → ι`, with representatives `rep c` (`i_𝔠`) and members `mem c : Fin (j c) → Fin k`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

/-- `Y = x - z` where `z + □_{t-2}` is the cell of scale `t - 2` containing `x` (`Y_𝔠`, with `x = x_{i_𝔠}`). -/
@[expose] noncomputable def gnsplitY (t : ℤ) (x : Vec d) : Vec d := x - latticePt (t - 2) (cellOf (t - 2) x)

private theorem gnsplit_norm_sub_cell (t : ℤ) (x : Vec d) :
    ‖x - latticePt (t - 2) (cellOf (t - 2) x)‖ ≤ (3 : ℝ) ^ (t - 2) / 2 := by
  have h3 : (0 : ℝ) < 3 ^ (t - 2) := zpow_pos (by norm_num) _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have := abs_sub_round (x i / 3 ^ (t - 2))
  simp only [Pi.sub_apply, latticePt, cellOf, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  rw [show x i - 3 ^ (t - 2) * (round (x i / 3 ^ (t - 2)) : ℝ) = 3 ^ (t - 2) * (x i / 3 ^ (t - 2) -
    round (x i / 3 ^ (t - 2))) by field_simp, abs_mul, abs_of_pos h3]
  nlinarith

/-- Cubes of the cells of two different classes are far apart. -/
private theorem gnsplit_sep {t : ℤ} {x x' y y' : Vec d}
    (hy : y ∈ cube (latticePt (t - 2) (cellOf (t - 2) x)) t)
    (hy' : y' ∈ cube (latticePt (t - 2) (cellOf (t - 2) x')) t)
    (hx : (Real.sqrt d + 2) * 3 ^ t ≤ ‖x - x'‖) : Real.sqrt d * 3 ^ t ≤ vecNorm (y - y') := by
  have h3 : (0 : ℝ) < 3 ^ t := zpow_pos (by norm_num) _
  have h32 : (3 : ℝ) ^ (t - 2) ≤ 3 ^ t := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hc : ∀ {x y : Vec d}, y ∈ cube (latticePt (t - 2) (cellOf (t - 2) x)) t →
      ‖y - latticePt (t - 2) (cellOf (t - 2) x)‖ ≤ 3 ^ t / 2 := fun {x y} hy ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (gndesc_mem_cube_iff.1 hy i).le
  set z := latticePt (t - 2) (cellOf (t - 2) x)
  set z' := latticePt (t - 2) (cellOf (t - 2) x')
  have e : x - x' = (y - y') + ((x - z) - (y - z)) - ((x' - z') - (y' - z')) := by abel
  have h1 : ‖x - x'‖ ≤ ‖y - y'‖ + (‖x - z‖ + ‖y - z‖) + (‖x' - z'‖ + ‖y' - z'‖) := by
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _)))
      (norm_sub_le _ _))
  have := gnsplit_norm_sub_cell t x
  have := gnsplit_norm_sub_cell t x'
  have := hc hy
  have := hc hy'
  refine le_trans ?_ (norm_le_vecNorm _)
  nlinarith

/-- `𝔹̃_i = 𝔹_{W_𝔠,Q_i}` on 𝓔: the ancestor of `Q_i` of scale `t - 2` is the cell `z_𝔠 + □_{t-2}` of the class. -/
theorem gnsplit_bt_eq [NeZero d] (M : ABKModel d) {k : ℕ} {ι : Type*} (cl : Fin k → ι) (rep : ι → Fin k)
    (hrep : ∀ c, cl (rep c) = c) {t : ℤ} (n : Fin k → ℤ) (hn : ∀ i, n i ≤ t - 2) (r : Fin k → Vec d)
    {u : Vec d} (hu : u ∈ gnsplitClassEvent cl t r) (i : Fin k) (ω : ℤ → ShellField d) :
    gnsplitBt M t n r u ω i = cubeMatrix M.nu_pos t (latticePt (t - 2) (cellOf (t - 2) (u + r (rep (cl i)))))
      (cube (latticePt (n i) (cellOf (n i) (u + r i))) (n i)) ω := by
  unfold gnsplitBt descentCentre
  rw [gnsplit_cellOf_cellOf (hn i), hu i (rep (cl i)) (by rw [hrep])]

private theorem gnsplit_cube_of_add {v a b : Vec d} {k l : ℤ} (h : cube (v + a) k ⊆ cube (v + b) l) :
    cube a k ⊆ cube b l := fun p hp ↦ by
  have := h (show v + p ∈ cube (v + a) k from by
    rw [gndesc_mem_cube_iff] at hp ⊢; simpa using hp)
  rw [gndesc_mem_cube_iff] at this ⊢
  simpa using this

/-- **(e.gen.product)** (`06:87`), for a fixed starting point `u ∈ 𝓔`: the expectation over the two independent
copies of the shells of `∏_𝔠 f_𝔠((𝔹̃_i)_{i∈𝔠}) g_𝔠((𝔹̃'_i)_{i∈𝔠})` is `∏_𝔠 π^𝔠_{Y_𝔠} f_𝔠 · π^𝔠_{Y_𝔠} g_𝔠`, where
`π^𝔠_y f = E f(𝔹_{□_t,Q})` for the cells of scales `n_i` of the points `y + r_i - r_{i_𝔠}` (`gnsplitB`). Needs the
points in `□_{m-2}`, `t ≤ m`, `n_i ≤ t - 2` and the classes `(√d + 2) 3^t`-separated. -/
theorem gnsplit_product [NeZero d] (hd : 2 ≤ d) (cstar γ : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M)
    {k : ℕ} {ι : Type*} [Fintype ι] (cl : Fin k → ι) (rep : ι → Fin k) (j : ι → ℕ) (mem : ∀ c, Fin (j c) → Fin k)
    (hrep : ∀ c, cl (rep c) = c) (hmem : ∀ c a, cl (mem c a) = c) {t m : ℤ} (htm : t ≤ m)
    (n : Fin k → ℤ) (hn : ∀ i, n i ≤ t - 2) (r : Fin k → Vec d)
    (hsep : ∀ i i', cl i ≠ cl i' → (Real.sqrt d + 2) * 3 ^ t ≤ ‖r i - r i'‖)
    {u : Vec d} (hu : u ∈ gnsplitClassEvent cl t r) (hxm : ∀ i, u + r i ∈ cube (0 : Vec d) (m - 2))
    (F G : ∀ c, (Fin (j c) → Mat d) →ᵇ ℝ) :
    ∫ ω, ∫ ω', ∏ c, (F c (fun a ↦ gnsplitBt M t n r u ω (mem c a)) *
        G c (fun a ↦ gnsplitBt M t n r u ω' (mem c a))) ∂M.P.toMeasure ∂M.P.toMeasure =
      ∏ c, ((∫ ω, F c (gnsplitB M t (fun a ↦ n (mem c a)) (fun a ↦ r (mem c a) - r (rep c))
          (gnsplitY t (u + r (rep c))) ω) ∂M.P.toMeasure) *
        ∫ ω, G c (gnsplitB M t (fun a ↦ n (mem c a)) (fun a ↦ r (mem c a) - r (rep c))
          (gnsplitY t (u + r (rep c))) ω) ∂M.P.toMeasure) := by
  classical
  set P := M.P.toMeasure
  set z : ι → Vec d := fun c ↦ latticePt (t - 2) (cellOf (t - 2) (u + r (rep c))) with hz
  set Q : ∀ c, Fin (j c) → Set (Vec d) := fun c a ↦
    cube (latticePt (n (mem c a)) (cellOf (n (mem c a)) (u + r (mem c a)))) (n (mem c a)) with hQ
  have hBt : ∀ c ω a, gnsplitBt M t n r u ω (mem c a) = cubeMatrix M.nu_pos t (z c) (Q c a) ω := fun c ω a ↦ by
    rw [gnsplit_bt_eq M cl rep hrep n hn r hu, hmem]
  have hQV : ∀ c a, Q c a ⊆ cube (z c) t := fun c a ↦ by
    have := gndesc_cube_subset_descentCentre (n := n (mem c a)) (s := t) (l := m - 2) (hn _) (by omega)
      (gndesc_cellOf_mem (by linarith [hn (mem c a)]) (hxm (mem c a)))
    have e : descentCentre (n (mem c a)) t (cellOf (n (mem c a)) (u + r (mem c a))) = z c := by
      unfold descentCentre
      rw [gnsplit_cellOf_cellOf (hn _), hu (mem c a) (rep c) (by rw [hmem, hrep])]
    rwa [e] at this
  have hdist : ∀ c c', c ≠ c' → ∀ y ∈ cube (z c) t, ∀ y' ∈ cube (z c') t,
      Real.sqrt d * (3 : ℝ) ^ t ≤ vecNorm (y - y') := fun c c' hcc y hy y' hy' ↦
    gnsplit_sep hy hy' (by
      rw [add_sub_add_left_eq_sub]; exact hsep _ _ (by rw [hrep, hrep]; exact hcc))
  have hind := gndesc_iIndepFun_cubeMatrix M hM t z Q (fun c a ↦ (cube_isDomain _ _).1.measurableSet) hQV hdist
  have hmeasZ : ∀ c, AEMeasurable (fun ω a ↦ cubeMatrix M.nu_pos t (z c) (Q c a) ω) P := fun c ↦
    aemeasurable_pi_iff.2 fun a ↦
      gndesc_aemeasurable_cubeMatrix M t (z c) (cube_isDomain _ _).1.measurableSet (hQV c a)
  have key : ∀ H : ∀ c, (Fin (j c) → Mat d) →ᵇ ℝ,
      ∫ ω, ∏ c, H c (fun a ↦ cubeMatrix M.nu_pos t (z c) (Q c a) ω) ∂P =
        ∏ c, ∫ ω, H c (fun a ↦ cubeMatrix M.nu_pos t (z c) (Q c a) ω) ∂P := fun H ↦
    hind.integral_fun_prod_comp (f := fun c ↦ ⇑(H c)) hmeasZ fun c ↦ (H c).continuous.aestronglyMeasurable
  have stat : ∀ c (H : (Fin (j c) → Mat d) →ᵇ ℝ),
      ∫ ω, H (fun a ↦ cubeMatrix M.nu_pos t (z c) (Q c a) ω) ∂P =
        ∫ ω, H (gnsplitB M t (fun a ↦ n (mem c a)) (fun a ↦ r (mem c a) - r (rep c))
          (gnsplitY t (u + r (rep c))) ω) ∂P := fun c H ↦ by
    have hQe : ∀ a, Q c a = cube (z c + latticePt (n (mem c a))
        (cellOf (n (mem c a)) (u + r (mem c a) - z c))) (n (mem c a)) := fun a ↦ by
      simp only [hQ]
      rw [← gnsplit_latticePt_cellOf_add (hn _) (cellOf (t - 2) (u + r (rep c))) (u + r (mem c a) - z c)]
      simp [hz]
    have hq : ∀ a, cube (latticePt (n (mem c a)) (cellOf (n (mem c a)) (u + r (mem c a) - z c)))
        (n (mem c a)) ⊆ cube 0 t := fun a ↦
      gnsplit_cube_of_add (v := z c) (b := 0) (by rw [add_zero, ← hQe]; exact hQV c a)
    have := gnsplit_integral_translate hd cstar γ hcstar M hM hRot H (z c) t _ (fun a ↦ n (mem c a)) hq
    have hY : ∀ a, gnsplitY t (u + r (rep c)) + (r (mem c a) - r (rep c)) = u + r (mem c a) - z c := fun a ↦ by
      simp only [gnsplitY, hz]; abel
    simp only [add_zero, ← hQe] at this
    refine this.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_))
    beta_reduce
    congr 1
    funext a
    unfold gnsplitB
    rw [hY]
  have hsplit : ∀ ω ω', ∏ c, (F c (fun a ↦ gnsplitBt M t n r u ω (mem c a)) *
      G c (fun a ↦ gnsplitBt M t n r u ω' (mem c a))) =
      (∏ c, F c (fun a ↦ cubeMatrix M.nu_pos t (z c) (Q c a) ω)) *
        ∏ c, G c (fun a ↦ cubeMatrix M.nu_pos t (z c) (Q c a) ω') := fun ω ω' ↦ by
    rw [← Finset.prod_mul_distrib]; simp only [hBt]
  simp_rw [hsplit, integral_const_mul]
  rw [integral_mul_const, key F, key G, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun c _ ↦ by rw [stat c (F c), stat c (G c)]

end IntermittentField
