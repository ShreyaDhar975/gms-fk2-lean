import FV.Open39Enum
import FV.Open39Det

/-!
# FV Lemma 39, centred estimate: pathwise inputs on the GMS I coupling

* `fvs_lenGt_shift`: FV Prop. 24 (`prop:outer-liminf`) along the index shift `bs` of GMS I's
  `Good.inner_outer` (re-assembled from `fvo_arc_det` and `fvo_liminf_det`; the loop/bubble
  convergence of GMS I Lemmas 2.10, 2.11, 2.13 is read off `Good` via `Good.max_approx`,
  `Good.class_I`).
* `fvs_alt`: consecutive run starts have opposite directions.
* `fvs_path`: from `Good`, `fvo_PathProps` and `fvs_RootTypes`, an enumeration with shrinking
  envelopes, a shift, and positive liminf perimeters for every loop.
* `fvs_U`, `fvs_U_of`, `fvs_Q_of`: the pathwise events used for the choice of the constants.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace FV

open GMS GMS.FK2 GMS.LP GMS.PS GMS.XA Sheffield

variable {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq}

/-- **Prop. 24 along the shift of `Good.inner_outer`.** -/
theorem fvs_lenGt_shift (G : Good Z Xs) (hP : fvo_PathProps Z) {σ : ℤ → ℝ}
    (E : StartEnum Z σ) {bs : ℕ → ℤ} (hS : fvs_Shift Z Xs σ bs) (j : ℤ) :
    fvs_LenGt Xs bs j 0 := by
  classical
  obtain ⟨SA, -⟩ := hS j
  have hft : ∀ᶠ n in atTop, IsFT (Xs n) (thetaD (Xs n) (j + bs n)) ∧
      fdir (Xs n) (thetaD (Xs n) (j + bs n)) = bdir Z (σ j) := by
    filter_upwards [SA.ev] with n h
    exact ⟨h.2.1.1.1, h.2.2.2⟩
  obtain ⟨⟨t, htT, -⟩, harc⟩ := fvo_arc_det hP (E.start j)
  obtain ⟨It, M⟩ := G.max_approx (E.start j) SA htT.1
  have hIt : ∀ᶠ n in atTop, It n ∈ LP.Iset (Xs n) (j + bs n) := by
    filter_upwards [M.ev, G.class_I (E.start j) SA htT.1 M] with n h1 h2
    rw [iset_eq (Xs n) (j + bs n) Xs (fun n => thetaD (Xs n) (j + bs n)) n rfl rfl,
      Finset.mem_filter, mem_maxS]
    exact ⟨h1, h2.2 htT.2⟩
  have hav : vZ Z (σ j) < vZ Z t :=
    (htT.1.2.1 ⟨le_rfl, (vZ_lt htT.1.1 (fvo_bdd hP.2.2.1 t)).le⟩).1
  obtain ⟨s, hs, hs1, hs2⟩ := harc t htT.1
  obtain ⟨c, hc, hev⟩ := fvo_liminf_det G.cont G.allm G.noflex G.conv (bdir Z (σ j)) hav
    (o := fun n => thetaD (Xs n) (j + bs n)) (i := It) hft (by
      filter_upwards [hIt] with n hn
      rwa [GMS.FK.iset_eq'] at hn) SA.limQm M.limm
    ⟨s, ⟨hs.1.le, hs.2.le⟩, by
      generalize (bdir Z (σ j)).swap = c
      cases c
      · exact hs2
      · exact hs1⟩
  exact ⟨c, hc, hev⟩

/-- Consecutive run starts have opposite directions. -/
lemma fvs_alt (G : Good Z Xs) {σ : ℤ → ℝ} (E : StartEnum Z σ) (j : ℤ) :
    bdir Z (σ (j - 1)) ≠ bdir Z (σ j) := by
  have hp := (E.start j).pred
  have hτ := hp.1
  have hge : σ (j - 1) ≤ predC Z (σ j) := by
    have := E.pred_ge (j - 1); rwa [sub_add_cancel] at this
  -- `bdir` of the predecessor differs from `bdir (σ j)`
  have hne : bdir Z (predC Z (σ j)) ≠ bdir Z (σ j) := by
    unfold bdir
    by_cases h : IsLeftConeTime Z (σ j)
    · rw [if_neg (fun h' => hp.2.1 h' h), if_pos h]; simp
    · rw [if_pos (hp.2.2 h), if_neg h]; simp
  rcases hge.lt_or_eq with hlt | heq
  · intro hb
    have hdir : IsLeftConeTime Z (σ (j - 1)) ↔ ¬ IsLeftConeTime Z (predC Z (σ j)) := by
      have hb' : bdir Z (σ (j - 1)) ≠ bdir Z (predC Z (σ j)) := fun h => hne (h ▸ hb)
      exact left_iff_of_bdir_ne hb'
    obtain ⟨s, hs, h1, h2⟩ := G.runs _ _ (E.start (j - 1)).1 hτ.1 hlt hdir
    obtain ⟨i, rfl⟩ := E.onto s hs
    have hi1 : j - 1 < i := E.mono.lt_iff_lt.1 h1
    have hi2 : i < j := E.mono.lt_iff_lt.1 (lt_of_le_of_lt h2 hτ.2.1)
    omega
  · rw [heq]; exact hne

/-- The pathwise data on a good realization. -/
theorem fvs_path (G : Good Z Xs) (hP : fvo_PathProps Z) (hR : fvs_RootTypes Z) :
    ∃ σ : ℤ → ℝ, StartEnum Z σ ∧ fvs_Shrink Z σ ∧ ∃ bs : ℕ → ℤ, fvs_Shift Z Xs σ bs ∧
      ∀ j, fvs_LenGt Xs bs j 0 := by
  obtain ⟨σ, E, hsh⟩ := fvs_startEnum G hR
  obtain ⟨bs, hbs⟩ := G.inner_outer E
  exact ⟨σ, E, hsh, bs, hbs, fvs_lenGt_shift G hP E hbs⟩

lemma fvs_LenGt_mono {bs : ℕ → ℤ} {j : ℤ} {c₀ c₁ : ℝ} (h : c₁ ≤ c₀)
    (H : fvs_LenGt Xs bs j c₀) : fvs_LenGt Xs bs j c₁ := by
  obtain ⟨c, hc, hev⟩ := H
  exact ⟨c, lt_of_le_of_lt h hc, hev⟩

/-- The first pathwise event: the selected hamburger loop has liminf perimeter `> a`. -/
def fvs_U (Z : ℝ → ℝ × ℝ) (Xs : ℕ → Seq) (d a : ℝ) : Prop :=
  ∃ σ : ℤ → ℝ, StartEnum Z σ ∧ fvs_Shrink Z σ ∧ ∃ bs : ℕ → ℤ, fvs_Shift Z Xs σ bs ∧
    (∀ j, fvs_LenGt Xs bs j 0) ∧ ∃ j₀ j₁ : ℤ, j₀ < j₁ ∧ bdir Z (σ j₀) = .H ∧
      -d < vZ Z (σ j₁) ∧ σ j₁ < d ∧ fvs_LenGt Xs bs j₀ a

lemma fvs_U_mono {d a a' : ℝ} (h : a' ≤ a) (H : fvs_U Z Xs d a) : fvs_U Z Xs d a' := by
  obtain ⟨σ, E, hsh, bs, hS, hL, j₀, j₁, h01, hH, h1, h2, hj₀⟩ := H
  exact ⟨σ, E, hsh, bs, hS, hL, j₀, j₁, h01, hH, h1, h2, fvs_LenGt_mono h hj₀⟩

/-- On a good realization, `fvs_U` holds for some `a = 1/(m+1)`. -/
theorem fvs_U_of (G : Good Z Xs) (hP : fvo_PathProps Z) (hR : fvs_RootTypes Z) {d : ℝ}
    (hd : 0 < d) : ∃ m : ℕ, fvs_U Z Xs d (1 / ((m : ℝ) + 1)) := by
  obtain ⟨σ, E, hsh, bs, hS, hL⟩ := fvs_path G hP hR
  obtain ⟨j₁, h1, h2⟩ := hsh d hd
  -- a hamburger-type loop below `j₁`
  have hj₀ : ∃ j₀, j₀ < j₁ ∧ bdir Z (σ j₀) = .H := by
    by_cases h : bdir Z (σ (j₁ - 1)) = .H
    · exact ⟨j₁ - 1, by omega, h⟩
    · refine ⟨j₁ - 1 - 1, by omega, ?_⟩
      have := fvs_alt G E (j₁ - 1)
      cases hb : bdir Z (σ (j₁ - 1 - 1)) <;> cases hb' : bdir Z (σ (j₁ - 1)) <;> simp_all
  obtain ⟨j₀, h01, hH⟩ := hj₀
  obtain ⟨c, hc, hev⟩ := hL j₀
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
  exact ⟨m, σ, E, hsh, bs, hS, hL, j₀, j₁, h01, hH, h1, h2, ⟨c, hm, hev⟩⟩

/-- From `fvs_U` and any `e > 0`, `fvs_Q` holds for some `b = 1/(m+1)`. -/
theorem fvs_Q_of {d a e : ℝ} (he : 0 < e) (H : fvs_U Z Xs d a) :
    ∃ m : ℕ, fvs_Q Z Xs d a e (1 / ((m : ℝ) + 1)) := by
  classical
  obtain ⟨σ, E, hsh, bs, hS, hL, j₀, j₁, h01, hH, h1, h2, hj₀⟩ := H
  obtain ⟨k, hk1, hk2⟩ := hsh e he
  choose c hc hev using hL
  set F := Finset.Icc k j₁
  by_cases hF : k ≤ j₁
  · have hne : F.Nonempty := ⟨k, by simp [F, hF]⟩
    have hmin : 0 < F.inf' hne c := (Finset.lt_inf'_iff _).2 fun j _ => hc j
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hmin
    refine ⟨m, σ, E, bs, hS, j₀, j₁, k, h01, hH, h1, h2, hk1, hk2, hj₀, fun j hkj hj1 => ?_⟩
    exact ⟨c j, lt_of_lt_of_le hm (Finset.inf'_le _ (by simp [F, hkj, hj1])), hev j⟩
  · refine ⟨0, σ, E, bs, hS, j₀, j₁, k, h01, hH, h1, h2, hk1, hk2, hj₀, fun j hkj hj1 => ?_⟩
    omega

end FV
