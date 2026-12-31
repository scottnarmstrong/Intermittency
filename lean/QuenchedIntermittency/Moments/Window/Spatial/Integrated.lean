module

public import QuenchedIntermittency.Moments.Window.Spatial.Factors
public import IntermittentField.Exponents.Joining.Copy.Shell
import QuenchedIntermittency.Moments.Window.Spatial.Integrands
import QuenchedIntermittency.Moments.Window.Spatial.ErrorMeasurable
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Exponents.Joining.WindowB.Agree
import IntermittentField.Exponents.Oscillation.Sum.Sum
import IntermittentField.Exponents.Maximal.Geometry
import AnomalousScaling.Weighted.Children.TreeChild

/-!
# Integrating the deterministic window bound

The original sample has the shell law. The copy agrees with it outside the
replacement cubes, so the deterministic comparison applies almost surely.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- After integration, the right side of the oscillation form of (e.mom.det) is a sum of joining-law
integrals. The oscillations of the windows have the order `t` and the maximal observables the order `p`. -/
theorem qiwin_integrate_oscillation (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (jd : ℕ) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (Cδ : ℝ) (n : ℤ) (p t : ℝ), 0 ≤ p → 1 ≤ t → ∀ (m l : ℤ) (r : ℕ), 0 < r → r ≤ 2 →
    ∀ (w : Fin r → Window d) (x : Fin r → Vec d),
    (∀ a, (w a).rot = 1 ∧ (w a).scale = l) → n + 2 ≤ l →
    ∀ hU : ∀ a, cube (x a) (l + jd + 4) ⊆ cube 0 m,
    Pairwise (Function.onFun Disjoint fun a ↦ cube (x a) (l + jd + 2)) →
    (∀ a, (w a).carrier ⊆ cube (x a) (l + jd)) →
    ∀ hW : ∀ a, cube (w a).centre (l - 4 + 4) ⊆ cube 0 m, ∀ ξ : Vec d,
    let Q := ⋃ a, cube (x a) (l + jd)
    let s := (r : ℝ) * t
    (∫⁻ ω, ∏ a, (cubeOscAvg M (l - 4) m (w a).centre ξ (hW a) ω ^ t *
        ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m (w a) ω) ∂M.P.toMeasure) ≤
      ENNReal.ofReal C ^ t * ∑ b, ∫⁻ q,
        (∏ a, qiwin_factor_of_orders M Cδ n m t p (w a) q.1) *
          ((qiwinB7_innerError M (l + jd) m (x b) q.1 * qiwinB7_outerError M (l + jd) m (x b) q.2) ^ (2 * s) *
            cubeOscAvg M (l + jd) m (x b) ξ (hU b) q.2 ^ s) ∂exjLaw M l Q := by
  obtain ⟨C, γ₀, hC, hγ₀, hdet⟩ := qiwin_oscillation_det d hd cstar hcstar jd
  refine ⟨C, γ₀, hC, hγ₀, ?_⟩
  intro γ hγ hγ₁ M hM hrot Cδ n p t hp ht m l r hr hr₂ w x hw hn hU hdisj hWQ hW ξ Q s
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hs : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) ht₀
  have hscale (a : Fin r) : (w a).scale = l := (hw a).2
  have hn' (a) : n + 2 ≤ (w a).scale := (hw a).2 ▸ hn
  let L (a : Fin r) (ω : ℤ → ShellField d) :=
    ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m (w a) ω
  let A := fun ω ↦ ∏ a, (cubeOscAvg M (l - 4) m (w a).centre ξ (hW a) ω ^ t * L a ω)
  let F := fun ω ↦ ∏ a, qiwin_factor_of_orders M Cδ n m t p (w a) ω
  let R (b : Fin r) (q : (ℤ → ShellField d) × (ℤ → ShellField d)) :=
    (qiwinB7_innerError M (l + jd) m (x b) q.1 * qiwinB7_outerError M (l + jd) m (x b) q.2) ^ (2 * s) *
      cubeOscAvg M (l + jd) m (x b) ξ (hU b) q.2 ^ s
  have hosc (i : ℤ) (y : Vec d) (hy : cube y (i + 4) ⊆ cube 0 m) : Measurable (cubeOscAvg M i m y ξ hy) := by
    unfold cubeOscAvg
    exact qiwinB6_measurable_oscillation M m _ _ ξ hy
  have hA : Measurable A := Finset.measurable_fun_prod _ fun a _ ↦ ((hosc _ _ _).pow_const t).mul
    (Finset.measurable_fun_sum _ fun j _ ↦
      wtChildren_measurable_flatObservable M Cδ (Pi.single j 1) m (hn' a) hp)
  have hF : Measurable F := Finset.measurable_fun_prod _ fun a _ ↦
    qiwin_measurable_factor_of_orders M Cδ hp (w a) (hn' a)
  have hJ (b : Fin r) : Measurable (fun q ↦ F q.1 * R b q) := by
    have hZ : Measurable (qiwinB7_innerError M (l + jd) m (x b)) :=
      (qiwinB5_borel_error M _ _ _).ennreal_ofReal
    have hZ' : Measurable (qiwinB7_outerError M (l + jd) m (x b)) :=
      (qiwinB5_borel_error M _ _ _).ennreal_ofReal
    exact (hF.comp measurable_fst).mul
      ((((hZ.comp measurable_fst).mul (hZ'.comp measurable_snd)).pow_const (2 * s)).mul
        (((hosc _ _ _).comp measurable_snd).pow_const s))
  have hpoint : ∀ᵐ q ∂exjLaw M l Q, A q.1 ≤ ENNReal.ofReal C ^ t * ∑ b, F q.1 * R b q := by
    filter_upwards [exjwin_coeff_agree_of_cutoff M l Q] with q hag
    have hb := hdet γ hγ hγ₁ M hM hrot t ht m l (Fin r) (by rwa [Fintype.card_fin])
      (fun a ↦ L a q.1) x (fun a ↦ (w a).centre) hU hdisj
      (fun a ↦ by rw [← hscale a, ← exmax_carrier_of_rot_one (hw a).1, hscale a]; exact hWQ a)
      q.1 q.2 (fun y hy ↦ hag m y (by simpa only [Q, Set.mem_compl_iff,
        Set.mem_iUnion, not_exists] using hy)) ξ
    rw [← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hC) ht₀, Fintype.card_fin] at hb
    rw [← Finset.mul_sum, ← mul_assoc]
    convert hb using 1
    · exact Finset.prod_congr rfl fun a _ ↦ by rw [cubeOscAvg_sub_four]
    · simp only [F, L, qiwin_factor_of_orders, hscale]
      congr 2
      funext b
      dsimp only [R, qiwinB7_innerError, qiwinB7_outerError, cubeOscAvg]
      rw [ENNReal.ofReal_mul (pow_nonneg (mul_nonneg
          (zero_le_one.trans (qiresampleZ_one_le ..)) (zero_le_one.trans (qiresampleZ_one_le ..))) _),
        ENNReal.ofReal_pow (mul_nonneg (zero_le_one.trans (qiresampleZ_one_le ..))
          (zero_le_one.trans (qiresampleZ_one_le ..))),
        ENNReal.ofReal_mul (zero_le_one.trans (qiresampleZ_one_le ..)),
        ENNReal.ofReal_pow (exosc_cubeOscillation_nonneg ..)]
      have hs' : 0 ≤ s / 2 := by positivity
      rw [ENNReal.mul_rpow_of_nonneg _ _ hs', ← ENNReal.rpow_natCast _ 4, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
      norm_num only [Nat.cast_ofNat]
      rw [show (4 : ℝ) * (s / 2) = 2 * s by ring, show (2 : ℝ) * (s / 2) = s by ring]
  change (∫⁻ ω, A ω ∂M.P.toMeasure) ≤
    ENNReal.ofReal C ^ t * ∑ b, ∫⁻ q, F q.1 * R b q ∂exjLaw M l Q
  rw [← exjLaw_map_fst M l Q, lintegral_map hA measurable_fst]
  refine (lintegral_mono_ae hpoint).trans_eq ?_
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun b _ ↦ hJ b),
    lintegral_finsetSum _ fun b _ ↦ hJ b]

/-- The cell averages of at most two windows against their oscillations and maximal observables, by the
homogeneity bound of the maximal observables. -/
theorem qiwin_prod_windowCellAvg_le {d : ℕ} [NeZero d] (M : ABKModel d) (Cδ : ℝ) {n m l : ℤ} {p : ℝ}
    (hp : 1 ≤ p) {r : ℕ} (hr : r ≤ 2) (w : Fin r → Window d)
    (hw : ∀ a, (w a).rot = 1 ∧ (w a).scale = l) (hn : n + 2 ≤ l) (hm : l ≤ m)
    (hsub : ∀ a, (w a).carrier ⊆ cube 0 m)
    (hI : ∀ a, cube (w a).centre ((w a).scale - 2) ⊆ cube 0 m)
    (hW : ∀ a, cube (w a).centre (l - 4 + 4) ⊆ cube 0 m) (ξ : Vec d) (ω : ℤ → ShellField d) :
    ∏ a, windowCellAvg M n m p (w a) (hn.trans_eq (hw a).2.symm) (hI a) ξ ω ≤
      ENNReal.ofReal (((d : ℝ) ^ 2) ^ p) * ∏ a, (cubeOscAvg M (l - 4) m (w a).centre ξ (hW a) ω ^ p *
        ∑ j : Fin d, flatObservable (sigmaBar M) Cδ M.nu n (Pi.single j 1) p m (w a) ω) := by
  have hscale (a : Fin r) : (w a).scale = l := (hw a).2
  have hcell (a : Fin r) : windowCellAvg M n m p (w a) (hn.trans_eq (hw a).2.symm) (hI a) ξ ω =
      ENNReal.ofReal (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (w a).centre (l - 2)} fun z ↦
        vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p) :=
    congrArg (fun t : ℤ ↦ ENNReal.ofReal
      (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (w a).centre (t - 2)} fun z ↦
        vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p)) (hscale a)
  simp only [hcell, cubeOscAvg_sub_four]
  exact qiwin_prod_cellAvg_le M Cδ hp (by rwa [Fintype.card_fin]) w hw hn hm hsub ω ξ

/-- After integration, the right side of (e.mom.det) is a sum of joining-law integrals. -/
theorem qiwinB7_integrate_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (jd : ℕ) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (Cδ : ℝ) (n : ℤ) (p : ℝ), 1 ≤ p → ∀ (m l : ℤ) (r : ℕ), 0 < r → r ≤ 2 →
    ∀ (w : Fin r → Window d) (x : Fin r → Vec d),
    ∀ hw : ∀ a, (w a).rot = 1 ∧ (w a).scale = l, ∀ hn : n + 2 ≤ l, l ≤ m →
    ∀ hU : ∀ a, cube (x a) (l + jd + 4) ⊆ cube 0 m,
    Pairwise (Function.onFun Disjoint fun a ↦ cube (x a) (l + jd + 2)) →
    (∀ a, (w a).carrier ⊆ cube (x a) (l + jd)) →
    ∀ hI : ∀ a, cube (w a).centre ((w a).scale - 2) ⊆ cube 0 m, ∀ ξ : Vec d,
    let Q := ⋃ a, cube (x a) (l + jd)
    let s := (r : ℝ) * p
    (∫⁻ ω, ∏ a, windowCellAvg M n m p (w a) (hn.trans_eq (hw a).2.symm) (hI a) ξ ω ∂M.P.toMeasure) ≤
      ENNReal.ofReal C ^ p * ∑ b, ∫⁻ q,
        (∏ a, qiwinB7_factor M Cδ n m p (w a) q.1) *
          ((qiwinB7_innerError M (l + jd) m (x b) q.1 * qiwinB7_outerError M (l + jd) m (x b) q.2) ^ (2 * s) *
            cubeOscAvg M (l + jd) m (x b) ξ (hU b) q.2 ^ s) ∂exjLaw M l Q := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := qiwin_integrate_oscillation d hd cstar hcstar jd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  refine ⟨(d : ℝ) ^ 2 * C, γ₀, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) hC, hγ₀, ?_⟩
  intro γ hγ hγ₁ M hM hrot Cδ n p hp m l r hr hr₂ w x hw hn hm hU hdisj hWQ hI ξ Q s
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hsub (a) : (w a).carrier ⊆ cube 0 m :=
    (hWQ a).trans ((compare_cube_mono _ (by omega : l + (jd : ℤ) ≤ l + jd + 4)).trans (hU a))
  have hW (a) : cube (w a).centre (l - 4 + 4) ⊆ cube 0 m := by
    rw [sub_add_cancel, ← (hw a).2, ← exmax_carrier_of_rot_one (hw a).1]
    exact hsub a
  refine (lintegral_mono fun ω ↦ qiwin_prod_windowCellAvg_le M Cδ hp hr₂ w hw hn hm hsub hI hW ξ ω).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ hp₀, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀, mul_assoc]
  exact mul_le_mul' le_rfl (H hγ hγ₁ M hM hrot Cδ n p p hp₀ hp m l r hr hr₂ w x hw hn hU hdisj hWQ hW ξ)

/-- After integration, the right side of (e.mom.det) is a sum of joining-law integrals. -/
theorem qiwinB7_integrate (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (jd : ℕ) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (Cδ : ℝ) (n : ℤ) (p : ℝ), 2 ≤ p → ∀ (m l : ℤ) (r : ℕ), 0 < r → r ≤ 2 →
    ∀ (w : Fin r → Window d) (x : Fin r → Vec d),
    ∀ hw : ∀ a, (w a).rot = 1 ∧ (w a).scale = l, ∀ hn : n + 2 ≤ l, l ≤ m →
    ∀ hU : ∀ a, cube (x a) (l + jd + 4) ⊆ cube 0 m,
    Pairwise (Function.onFun Disjoint fun a ↦ cube (x a) (l + jd + 2)) →
    (∀ a, (w a).carrier ⊆ cube (x a) (l + jd)) →
    ∀ hI : ∀ a, cube (w a).centre ((w a).scale - 2) ⊆ cube 0 m, ∀ ξ : Vec d,
    let Q := ⋃ a, cube (x a) (l + jd)
    let s := (r : ℝ) * p
    (∫⁻ ω, ∏ a, windowCellAvg M n m p (w a) (hn.trans_eq (hw a).2.symm) (hI a) ξ ω ∂M.P.toMeasure) ≤
      ENNReal.ofReal C ^ p * ∑ b, ∫⁻ q,
        (∏ a, qiwinB7_factor M Cδ n m p (w a) q.1) *
          ((qiwinB7_innerError M (l + jd) m (x b) q.1 * qiwinB7_outerError M (l + jd) m (x b) q.2) ^ (2 * s) *
            cubeOscAvg M (l + jd) m (x b) ξ (hU b) q.2 ^ s) ∂exjLaw M l Q := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := qiwinB7_integrate_of_one_le d hd cstar hcstar jd
  exact ⟨C, γ₀, hC, hγ₀, fun {γ} hγ hγ₁ M hM hrot Cδ n p hp ↦
    H (γ := γ) hγ hγ₁ M hM hrot Cδ n p (one_le_two.trans hp)⟩

end QuenchedIntermittency.Moments
