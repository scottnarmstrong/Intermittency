module

public import IntermittentField.Genealogy.Split.MomentU
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Descent.Startup

/-! # Functionals of the cell of a translated point (`06:34`, `06:100`)

For a point law `μ` with density at most `K |□_{s-2}|⁻¹` and `u + r ∈ □_{s-2}` a.e., independent of the
shells, `E F(Q(u + r), ω) ≤ K E ⨍_Q F(Q, ω)`, and the cell is a.e. measurable in `(u, ω)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The cells of `cellIndex d n s` are the cubes of scale `n` inside `□_s`. -/
theorem gncells_cube_sub {n s : ℤ} (hn : n ≤ s) {y : Fin d → ℤ} (hy : y ∈ cellIndex d n s) :
    cube (latticePt n y) n ⊆ cube (0 : Vec d) s := by
  rw [← gndesc_cellIndex_eq hn] at hy; exact hy

theorem gncells_cellIndex_mono {n s : ℤ} (hn : n ≤ s - 2) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n (s - 2)) : y ∈ cellIndex d n s := by
  rw [← gndesc_cellIndex_eq (by omega : n ≤ s)]
  exact (gncells_cube_sub hn hy).trans (gnsplit_cube_mono (by omega))

/-- **The remark of `06:34` for a translated point**: `E F(Q(u + r), ω) ≤ K E ⨍_Q F(Q, ω)`. -/
theorem gncells_lintegral_cell {μ : Measure (Vec d)} [IsProbabilityMeasure μ] (M : ABKModel d) {K : ℝ}
    (hK : 0 ≤ K) {n s : ℤ} (hn : n ≤ s - 2)
    (hdens : μ ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (s - 2)))) •
      volume.restrict (cube (0 : Vec d) (s - 2)))
    (r : Vec d) (hr : ∀ᵐ u ∂μ, u + r ∈ cube (0 : Vec d) (s - 2))
    (F : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ) (hF : ∀ y ∈ cellIndex d n (s - 2),
      AEMeasurable (F y) M.P.toMeasure) (hF0 : ∀ y ω, 0 ≤ F y ω) :
    ∫⁻ p, ENNReal.ofReal (F (cellOf n (p.1 + r)) p.2) ∂μ.prod M.P.toMeasure ≤
      ENNReal.ofReal K * ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (s - 2)) fun y ↦ F y ω)
        ∂M.P.toMeasure := by
  classical
  set P := μ.prod M.P.toMeasure with hP
  set Psh := M.P.toMeasure
  set F' : (Fin d → ℤ) → (ℤ → ShellField d) → ℝ := fun y ω ↦
    if y ∈ cellIndex d n (s - 2) then F y ω else 0 with hF'
  have hPmap : P.map Prod.snd = Psh := by rw [hP, Measure.map_snd_prod]; simp
  have hFm : ∀ y, AEMeasurable (F' y) (P.map Prod.snd) := fun y ↦ by
    rw [hPmap]
    by_cases hy : y ∈ cellIndex d n (s - 2)
    · simpa only [hF', hy, ite_true] using hF y hy
    · simpa only [hF', hy, ite_false] using aemeasurable_const
  have hF'0 : ∀ y ω, 0 ≤ F' y ω := fun y ω ↦ by
    simp only [hF']; split_ifs
    · exact hF0 y ω
    · exact le_rfl
  have hx : Measurable fun p : Vec d × (ℤ → ShellField d) ↦ p.1 + r := measurable_fst.add_const _
  have hind : IndepFun (fun p : Vec d × (ℤ → ShellField d) ↦ p.1 + r) Prod.snd P :=
    indepFun_prod (X := fun u : Vec d ↦ u + r) (Y := fun ω : ℤ → ShellField d ↦ ω)
      (measurable_id.add_const _) measurable_id
  have hmapx : P.map (fun p : Vec d × (ℤ → ShellField d) ↦ p.1 + r) = μ.map (· + r) := by
    rw [show (fun p : Vec d × (ℤ → ShellField d) ↦ p.1 + r) = (· + r) ∘ Prod.fst from rfl,
      ← Measure.map_map (g := fun u : Vec d ↦ u + r) (measurable_id.add_const _) measurable_fst, hP,
      Measure.map_fst_prod]
    simp
  have hdens' : P.map (fun p : Vec d × (ℤ → ShellField d) ↦ p.1 + r) ≤
      (ENNReal.ofReal K / volume (cube (0 : Vec d) (s - 2))) •
        volume.restrict (cube (0 : Vec d) (s - 2)) := by
    rw [hmapx, ← gnsplit_dens_form K hK]
    exact gnsplit_map_add_le r hdens hr
  have key := gndesc_lintegral_point hx measurable_snd hind hK hn hdens' F' hFm hF'0
  have hae : ∀ᵐ p ∂P, p.1 + r ∈ cube (0 : Vec d) (s - 2) := Measure.quasiMeasurePreserving_fst.ae hr
  refine (lintegral_mono_ae ?_).trans (key.trans (le_of_eq ?_))
  · filter_upwards [hae] with p hp
    have hc := gndesc_cellOf_mem hn hp
    simp only [hF', hc, ite_true, le_refl]
  · congr 1
    have hcA : ∀ ω, cellAvg (cellIndex d n (s - 2)) (fun y ↦ F' y ω) =
        cellAvg (cellIndex d n (s - 2)) fun y ↦ F y ω := fun ω ↦ by
      congr 1; funext y; simp only [hF', y.2, ite_true]
    simp only [hcA]
    calc _ = ∫⁻ ω, _ ∂(P.map Prod.snd) :=
          (lintegral_map' (by rw [hPmap]; exact (gndesc_aemeasurable_cellAvg
            (finite_cellIndex d n (s - 2)) fun y ↦ hF y y.2).ennreal_ofReal)
            measurable_snd.aemeasurable).symm
      _ = _ := by rw [hPmap]

/-- The cell of the point `u + r` is a.e. measurable in `(u, ω)` if every cell is a.e. measurable in `ω`. -/
theorem gncells_aemeasurable_cell {μ : Measure (Vec d)} [SFinite μ] (M : ABKModel d) {n s : ℤ}
    (hn : n ≤ s - 2) (r : Vec d) (hr : ∀ᵐ u ∂μ, u + r ∈ cube (0 : Vec d) (s - 2))
    {E : Type*} [MeasurableSpace E] [Zero E] (G : (Fin d → ℤ) → (ℤ → ShellField d) → E)
    (hG : ∀ y ∈ cellIndex d n s, AEMeasurable (G y) M.P.toMeasure) :
    AEMeasurable (fun p : Vec d × (ℤ → ShellField d) ↦ G (cellOf n (p.1 + r)) p.2)
      (μ.prod M.P.toMeasure) := by
  classical
  set G₁ : (Fin d → ℤ) → (ℤ → ShellField d) → E := fun z ω ↦
    if z ∈ cellIndex d n s then G z ω else 0 with hG₁
  have hmeas : ∀ z, AEMeasurable (G₁ z) M.P.toMeasure := fun z ↦ by
    by_cases hz : z ∈ cellIndex d n s
    · simpa only [hG₁, hz, ite_true] using hG z hz
    · simp only [hG₁, hz, ite_false]; exact aemeasurable_const
  choose G' hG'm hG'e using fun z ↦ (hmeas z)
  have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ z, G₁ z ω = G' z ω := ae_all_iff.2 fun z ↦ hG'e z
  have hH : Measurable fun p : Vec d × (ℤ → ShellField d) ↦ G' (cellOf n (p.1 + r)) p.2 := by
    have h1 : Measurable fun q : (Fin d → ℤ) × (ℤ → ShellField d) ↦ G' q.1 q.2 :=
      measurable_from_prod_countable_right hG'm
    exact h1.comp (((gndesc_measurable_cellOf n).comp (measurable_fst.add_const _)).prodMk
      measurable_snd)
  refine hH.aemeasurable.congr ?_
  have h2 : ∀ᵐ p ∂(μ.prod M.P.toMeasure), ∀ z, G₁ z p.2 = G' z p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hall
  have h3 : ∀ᵐ p ∂(μ.prod M.P.toMeasure), p.1 + r ∈ cube (0 : Vec d) (s - 2) :=
    Measure.quasiMeasurePreserving_fst.ae hr
  filter_upwards [h2, h3] with p hp2 hp3
  have hc : cellOf n (p.1 + r) ∈ cellIndex d n s :=
    gndesc_cellOf_mem (by linarith) (gnsplit_cube_mono (by omega) hp3)
  have := hp2 (cellOf n (p.1 + r))
  simp only [hG₁, hc, ite_true] at this
  exact this.symm

end IntermittentField
