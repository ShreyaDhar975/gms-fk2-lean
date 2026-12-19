import FV.Open39Defs

/-!
# FV Lemma 39, centred estimate: the deterministic steps (`FV/Open39Det.lean`)

Source: `source/finite_volume_proof_reviewed.tex`, l.4087-4119.

* `fvs_core_eventually`: on the pathwise event `fvs_Q Z Xs d a e b`, the event
  `fvs_CoreL (Xs n) ⌈dn⌉ ⌈en⌉ n a b` holds for all large `n`. The switch pairs at `0` of `Xs n`
  are indexed by `cnt` (the number of switch times below), so only the eventual identity
  `cnt (ι_{j+bⁿ}) = j + bⁿ` of `fvs_Shift` is used (no infinitude of switches is needed).
* `fvs_CoreL_of`: locality of `fvs_CoreL` on the window `[-D, D]` (for all-matched words).
* `fvs_core_of_coreL`: with FV Result 21's good event at scale `D`, the upper half of the
  qualification of `θ₀` holds, so `fvs_CoreL` gives `fvl_c_Core`.
-/

open MeasureTheory Set Filter Topology
open Sheffield GMS GMS.PS GMS.XA GMS.LP GMS.FK
open scoped Classical

noncomputable section

namespace FV

/-! ### Locality and the upper qualification -/

/-- **Locality of `fvs_CoreL`.** -/
theorem fvs_CoreL_of {X X' : Seq} (hA : AllM X) (hA' : AllM X') {D N : ℤ}
    (h : ∀ j, -D ≤ j → j ≤ D → X j = X' j) {r : ℕ} {a b : ℝ}
    (hC : fvs_CoreL X D N r a b) : fvs_CoreL X' D N r a b := by
  obtain ⟨ι₀, θ₀, ι₁, θ₁, h0, hH0, hq0, h1, h01, hD1, hD2, hb⟩ := hC
  have hn01 := fvl_c_sw_nest h0 h1 h01.le
  have e1 := (fvl_g_FT h h1.2.1.1.1 hD1 hD2).2
  have h1' := fvl_g_sw h h1 hD1 hD2
  refine ⟨ι₀, θ₀, ι₁, θ₁, fvl_g_sw h h0 (by omega) (by omega), ?_, ?_, h1', h01,
    by rw [e1]; exact hD1, hD2, fun ι θ hw' hle hnot => ?_⟩
  · rw [fvl_g_fdir h h0.2.1.1.1 (by omega) (by omega)]; exact hH0
  · rw [← fvl_g_outerLen hA hA' h h0.2.1.1.1 (by omega) (by omega)]; exact hq0
  · have hn := fvl_c_sw_nest hw' h1' hle
    have hsy := fvl_g_symm h
    have hs : -D ≤ mOf X' θ := by rw [e1] at hn; omega
    have ht : θ ≤ D := by omega
    have hw := fvl_g_sw hsy hw' hs ht
    have e := (fvl_g_FT hsy hw'.2.1.1.1 hs ht).2
    rw [← e] at hnot
    have := hb ι θ hw hle hnot
    rwa [fvl_g_outerLen hA hA' h hw.2.1.1.1 (by rw [e]; exact hs) ht] at this

/-- **Upper qualification of `θ₀` from FV Result 21's good event at scale `D`.** -/
theorem fvs_core_of_coreL {X : Seq} {D : ℕ} {N : ℤ} {r : ℕ} {a b A' : ℝ} (ha : 0 < a)
    (hC : fvs_CoreL X D N r a b) (hS : fvl_c_Small X D A')
    (hA : A' * Real.sqrt D ≤ Real.sqrt r / a + 1) : fvl_c_Core X D N r a b := by
  obtain ⟨ι₀, θ₀, ι₁, θ₁, h0, hH0, hq0, h1, h01, hD1, hD2, hb⟩ := hC
  have hn := fvl_c_sw_nest h0 h1 h01.le
  have hL := hS θ₀ (fvl_c_rootOK h0) (by omega) (by omega)
  refine ⟨ι₀, θ₀, ι₁, θ₁, h0, hH0, ⟨hq0, ?_⟩, h1, h01, hD1, hD2, hb⟩
  have hra : 0 ≤ Real.sqrt r / a := by positivity
  rcases le_or_gt 0 (fvc_outerLen X θ₀) with h | h
  · have : ((fvc_outerLen X θ₀).toNat : ℝ) = (fvc_outerLen X θ₀ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h
    linarith
  · rw [Int.toNat_of_nonpos h.le]; push_cast; linarith

/-! ### Helpers for the eventual core event -/

lemma fvs_sw_of {X : Seq} {ι θ : ℤ} (hs : IsSwitchD X ι) (hn : IsNextD X ι θ) (h1 : 1 ≤ ι) :
    fvl_sw X 0 ι θ := by
  obtain ⟨θ', hw⟩ := (fvl_c_sw_iff h1).2 hs
  have : θ' = θ := (fvl_c_nextD hw).symm.trans (nextD_eq hn)
  subst this; exact hw

lemma fvs_cnt_mono {X : Seq} {a b : ℤ} (h : a ≤ b) : cnt X a ≤ cnt X b :=
  Nat.count_monotone _ (Int.toNat_le_toNat h)

lemma fvs_lt_of_cnt {X : Seq} {a b : ℤ} (h : cnt X a < cnt X b) : a < b := by
  by_contra h'
  exact absurd (fvs_cnt_mono (X := X) (not_lt.1 h')) (not_le.2 h)

lemma fvs_ev_pos {f : ℕ → ℤ} {τ : ℝ} (hτ : 0 < τ)
    (h : Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 τ)) : ∀ᶠ n in atTop, 1 ≤ f n := by
  filter_upwards [h.eventually (lt_mem_nhds hτ)] with n hn
  by_contra hc
  have h0 : (f n : ℝ) ≤ 0 := by exact_mod_cast (by omega : f n ≤ 0)
  have := div_nonpos_of_nonpos_of_nonneg h0 (Nat.cast_nonneg (α := ℝ) n)
  linarith

lemma fvs_ev_le {f : ℕ → ℤ} {s d : ℝ} (hs : s < d)
    (h : Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n : ℕ in atTop, f n ≤ (⌈d * n⌉₊ : ℤ) := by
  filter_upwards [h.eventually (gt_mem_nhds hs), eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 : (f n : ℝ) < d * n := by rwa [div_lt_iff₀ hn0] at hn
  have h2 : d * n ≤ (⌈d * n⌉₊ : ℝ) := Nat.le_ceil _
  have : (f n : ℝ) ≤ (((⌈d * n⌉₊ : ℕ) : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

lemma fvs_ev_ge {f : ℕ → ℤ} {v d : ℝ} (hv : -d < v)
    (h : Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 v)) :
    ∀ᶠ n : ℕ in atTop, -(⌈d * n⌉₊ : ℤ) ≤ f n := by
  filter_upwards [h.eventually (lt_mem_nhds hv), eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 : -d * n < f n := by rwa [lt_div_iff₀ hn0] at hn
  have h2 : d * n ≤ (⌈d * n⌉₊ : ℝ) := Nat.le_ceil _
  have : -(((⌈d * n⌉₊ : ℕ) : ℤ) : ℝ) ≤ (f n : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- A liminf perimeter bound `> c₀` gives `c₀ √n + 1 ≤ len` for large `n`. -/
lemma fvs_lenGt_ev {Xs : ℕ → Seq} {bs : ℕ → ℤ} {j : ℤ} {c₀ : ℝ} (h : fvs_LenGt Xs bs j c₀) :
    ∀ᶠ n : ℕ in atTop,
      c₀ * √(n : ℝ) + 1 ≤ (fvc_outerLen (Xs n) (thetaD (Xs n) (j + bs n)) : ℝ) := by
  obtain ⟨c, hc, hev⟩ := h
  have hs : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hev, hs.eventually_ge_atTop (1 / (c - c₀)), eventually_ge_atTop 1]
    with n hn hsq hn1
  have hpos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  have h1 := (le_div_iff₀ hpos).1 hn
  have hcc : 0 < c - c₀ := by linarith
  have h2 := (div_le_iff₀ hcc).1 hsq
  nlinarith

/-- For each `j`, eventually `(ι_{j+bⁿ}, θ_{j+bⁿ})` is a switch pair at `0` of direction
`bdir Z (σ j)`, counted by `cnt`. -/
lemma fvs_ev_switch {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq} {σ : ℤ → ℝ} {bs : ℕ → ℤ}
    (E : StartEnum Z σ) (hS : fvs_Shift Z Xs σ bs) (j : ℤ) :
    ∀ᶠ n in atTop, fvl_sw (Xs n) 0 (iotaD (Xs n) (j + bs n)) (thetaD (Xs n) (j + bs n)) ∧
      fdir (Xs n) (thetaD (Xs n) (j + bs n)) = bdir Z (σ j) ∧
      (cnt (Xs n) (iotaD (Xs n) (j + bs n)) : ℤ) = j + bs n := by
  obtain ⟨SA, hc⟩ := hS j
  have hτ : 0 < predC Z (σ j) := (E.start j).pred.1.1.2.2
  filter_upwards [SA.ev, hc, fvs_ev_pos (f := fun n => iotaD (Xs n) (j + bs n)) hτ SA.limI]
    with n h1 h2 h3
  exact ⟨fvs_sw_of h1.1 h1.2.1 h3, h1.2.2.2, h2⟩

/-! ### The eventual core event -/

/-- **The core event holds eventually on the pathwise event** (l.4087-4119). -/
theorem fvs_core_eventually {Z : ℝ → ℝ × ℝ} {Xs : ℕ → Seq} {d a e b : ℝ}
    (hd : 0 < d) (ha : 0 < a) (he : 0 < e) (hb : 0 < b) (hQ : fvs_Q Z Xs d a e b) :
    ∀ᶠ n : ℕ in atTop, fvs_CoreL (Xs n) (⌈d * n⌉₊ : ℤ) (⌈e * n⌉₊ : ℤ) n a b := by
  obtain ⟨σ, E, bs, hS, j₀, j₁, k, h01, hH, hd1, hd2, he1, he2, hL0, hLb⟩ := hQ
  have hfin := (Set.finite_Icc k j₁).eventually_all.2
    fun j hj => (fvs_ev_switch E hS j).and (fvs_lenGt_ev (hLb j hj.1 hj.2))
  filter_upwards [fvs_ev_switch E hS j₀, fvs_ev_switch E hS j₁, fvs_ev_switch E hS k,
    fvs_lenGt_ev hL0, hfin,
    fvs_ev_le (f := fun n => thetaD (Xs n) (j₁ + bs n)) hd2 (hS j₁).1.limQ,
    fvs_ev_ge (f := fun n => mOf (Xs n) (thetaD (Xs n) (j₁ + bs n))) hd1 (hS j₁).1.limQm,
    fvs_ev_le (f := fun n => thetaD (Xs n) (k + bs n)) he2 (hS k).1.limQ,
    fvs_ev_ge (f := fun n => mOf (Xs n) (thetaD (Xs n) (k + bs n))) he1 (hS k).1.limQm]
    with n s0 s1 sk l0 hf u1 v1 uk vk
  set X := Xs n with hX
  refine ⟨iotaD X (j₀ + bs n), thetaD X (j₀ + bs n), iotaD X (j₁ + bs n),
    thetaD X (j₁ + bs n), s0.1, s0.2.1.trans hH, ?_, s1.1, ?_, v1, u1, ?_⟩
  · have hsq : 0 ≤ a * √(n : ℝ) := by positivity
    have hnn : 0 ≤ fvc_outerLen X (thetaD X (j₀ + bs n)) := by
      have : (0 : ℝ) ≤ (fvc_outerLen X (thetaD X (j₀ + bs n)) : ℝ) := by linarith
      exact_mod_cast this
    rw [show (((fvc_outerLen X (thetaD X (j₀ + bs n))).toNat : ℕ) : ℝ) =
      (fvc_outerLen X (thetaD X (j₀ + bs n)) : ℝ) by exact_mod_cast Int.toNat_of_nonneg hnn]
    linarith
  · apply fvs_lt_of_cnt (X := X)
    have := s0.2.2; have := s1.2.2; omega
  · intro ι θ hw hle hnot
    have hι1 : 1 ≤ ι := by have := hw.1.2.2; omega
    have hsw : IsSwitchD X ι := (fvl_c_sw_iff hι1).1 ⟨θ, hw⟩
    have hio : iotaD X (cnt X ι) = ι := iotaD_cnt hsw
    have hth : thetaD X (cnt X ι) = θ := by rw [thetaD, hio, fvl_c_nextD hw]
    have hcle : (cnt X ι : ℤ) ≤ j₁ + bs n := by
      rw [← s1.2.2]; exact_mod_cast fvs_cnt_mono hle
    by_cases hck : (cnt X ι : ℤ) < k + bs n
    · exfalso
      have hlt : ι < iotaD X (k + bs n) := fvs_lt_of_cnt (X := X) (by have := sk.2.2; omega)
      have hn := fvl_c_sw_nest hw sk.1 hlt.le
      exact hnot ⟨by omega, by omega⟩
    · have hj : (cnt X ι : ℤ) - bs n ∈ Icc k j₁ := ⟨by omega, by omega⟩
      have := (hf _ hj).2
      rw [show (cnt X ι : ℤ) - bs n + bs n = (cnt X ι : ℤ) by omega, hth] at this
      linarith

end FV
