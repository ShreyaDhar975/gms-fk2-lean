import FV.ConesMaxI

/-!
# FV §16: assertion 5 of Theorem 1.2 (first times `τ^{a,r}`)

Source: `source/finite_volume_proof_reviewed.tex` l.5740–5765.

* `fvg_mx_tau_lt2`: `τ^{a,r} < 2` (Proposition 13, `nearFull`).
* `fvg_mx_tau_ub`: records after `τ` (`recTau`) give a maximal interval ending in `(τ, τ+ε)` of
  span `> r` containing a rational point; by the marks the discrete first times are eventually
  `< τ + ε`.
* `fvg_mx_tau_lb`: subsequential limits of discrete first times carry a cone of duration `r`
  (discrete link + uniform convergence), hence are `≥ τ`.
* `fvg_item5`: assertion 5.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

section Tau

variable {z : ℝ → ℝ × ℝ} {D : Set ℝ} {S : Set (ℝ × ℝ)} {Xs : ℕ → Seq}

lemma fvg_mx_tau_lt2 (hR : fvg_Reg z D S) {a r : ℝ} (ha2 : a < 2) (hr2 : r < 2) :
    fvg_tau z 2 a r < 2 := by
  obtain ⟨s, t, hs0, hsε, htε, ht2, hc⟩ :=
    hR.nearFull (min (2 - a) ((2 - r) / 2)) (lt_min (by linarith) (by linarith))
  have h1 := min_le_left (2 - a) ((2 - r) / 2)
  have h2 := min_le_right (2 - a) ((2 - r) / 2)
  refine lt_of_le_of_lt (fvg_ex_tau_le z a r (u := t) (max_le (by linarith) (by linarith))
    ht2.le fun x hx => hc x ⟨by linarith [hx.1], hx.2⟩) ht2

lemma fvg_mx_tau_lb (hR : fvg_Reg z D S)
    (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2, dist (fvg_Zn n (Xs n) t) (z t) < ε)
    {a r : ℝ} (ha0 : 0 < a) (hr0 : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i : ℕ, TauCand n a r (Xs n) i → fvg_tau z 2 a r - ε < (i : ℝ) / n := by
  set τ := fvg_tau z 2 a r
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨φ, hφ, hP⟩ := Filter.extraction_of_frequently_atTop
    (hne.and_eventually (eventually_ge_atTop 1))
  have hP' : ∀ k, ∃ i : ℕ, TauCand (φ k) a r (Xs (φ k)) i ∧ (i : ℝ) / (φ k) ≤ τ - ε := fun k => by
    have := (hP k).1; push Not at this; exact this
  choose I hI hIle using hP'
  have hM : ∀ k, ∃ m : ℤ, phi (Xs (φ k)) (I k) = some m ∧
      (φ k : ℝ) * r - 1 ≤ (I k : ℝ) - m := fun k => (hI k).2.2.2
  choose M hMphi hMr using hM
  have hn1 : ∀ k, 1 ≤ φ k := fun k => (hP k).2
  have hn0 : ∀ k, (0 : ℝ) < φ k := fun k => by exact_mod_cast hn1 k
  have hFT : ∀ k, FT (Xs (φ k)) (M k) (I k) := fun k =>
    ⟨(hI k).2.2.1, fve_ep_phi_flex (hI k).2.2.1 (hMphi k)⟩
  have hI1 : ∀ k, (1 : ℤ) ≤ (I k : ℤ) := fun k => by
    have h1 : (0 : ℝ) < I k := lt_of_lt_of_le (mul_pos (hn0 k) ha0) (hI k).1
    have : 0 < I k := by exact_mod_cast h1
    omega
  have hM1 : ∀ k, 1 ≤ M k := fun k =>
    fve_ep_internal (hW (φ k)).1 (hI1 k) (by exact_mod_cast (hI k).2.1) (hFT k).2
  have hD := fun k => fvg_mx_disc (hn1 k) (hW (φ k)).2 (by linarith [hM1 k]) (hFT k)
  set p : ℕ → ℝ × ℝ := fun k => ((M k : ℝ) / φ k, (((I k : ℤ) : ℝ) - 1) / φ k)
  have hpm : ∀ k, p k ∈ Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) 2 := fun k => by
    have hd := (hD k).2.2.1
    have hM : 0 ≤ (M k : ℝ) / φ k := div_nonneg (by exact_mod_cast (by linarith [hM1 k] :
      (0 : ℤ) ≤ M k)) (hn0 k).le
    have hI2 : ((I k : ℝ)) ≤ 2 * φ k := by exact_mod_cast (hI k).2.1
    have hI : (((I k : ℤ) : ℝ) - 1) / φ k ≤ 2 := by
      rw [div_le_iff₀ (hn0 k)]; push_cast; linarith
    exact ⟨⟨hM, by linarith⟩, ⟨by linarith, hI⟩⟩
  obtain ⟨⟨V', T'⟩, -, ψ, hψ, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hpm
  have hφψ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hconv' : ∀ ε > 0, ∀ᶠ k in atTop, ∀ s ∈ Icc (0 : ℝ) 2,
      dist (fvg_Zn (φ (ψ k)) (Xs (φ (ψ k))) s) (z s) < ε := fun ε hε =>
    hφψ.tendsto_atTop.eventually (hconv ε hε)
  have hV : Tendsto (fun k => (p (ψ k)).1) atTop (𝓝 V') := hlim.fst_nhds
  have hT : Tendsto (fun k => (p (ψ k)).2) atTop (𝓝 T') := hlim.snd_nhds
  obtain ⟨hcV, -⟩ := fvg_mx_lim hR.cont hconv' hV hT (fun k => (hD (ψ k)).2.2.1)
    (fun k => (hpm (ψ k)).1.1) (fun k => (hpm (ψ k)).2.2) (fun k => (hD (ψ k)).1)
    (fun k => (hD (ψ k)).2.1)
  have h1n : Tendsto (fun k => (1 : ℝ) / (φ (ψ k) : ℕ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hφψ.tendsto_atTop
  have hV0 : 0 ≤ V' := ge_of_tendsto hV (Eventually.of_forall fun k => (hpm (ψ k)).1.1)
  have hTa : a ≤ T' := by
    refine le_of_tendsto_of_tendsto (by simpa using tendsto_const_nhds.sub h1n) hT
      (Eventually.of_forall fun k => ?_)
    show a - ((φ (ψ k) : ℕ) : ℝ)⁻¹ ≤ (((I (ψ k) : ℤ) : ℝ) - 1) / φ (ψ k)
    rw [sub_div, one_div]; push_cast
    have := (le_div_iff₀ (hn0 (ψ k))).2 (by linarith [(hI (ψ k)).1] :
      a * φ (ψ k) ≤ (I (ψ k) : ℝ))
    linarith
  have hTτ : T' ≤ τ - ε := le_of_tendsto hT (Eventually.of_forall fun k => by
    show (((I (ψ k) : ℤ) : ℝ) - 1) / φ (ψ k) ≤ τ - ε
    have := hIle (ψ k)
    have h2 : (((I (ψ k) : ℤ) : ℝ) - 1) / φ (ψ k) ≤ (I (ψ k) : ℝ) / φ (ψ k) :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (hn0 _).le
    linarith)
  have hTV : r ≤ T' - V' := by
    refine le_of_tendsto_of_tendsto
      (by simpa using (tendsto_const_nhds (x := r)).sub (h1n.const_mul 2)) (hT.sub hV)
      (Eventually.of_forall fun k => ?_)
    show r - 2 * ((φ (ψ k) : ℕ) : ℝ)⁻¹ ≤
      (((I (ψ k) : ℤ) : ℝ) - 1) / φ (ψ k) - (M (ψ k) : ℝ) / φ (ψ k)
    rw [← sub_div, le_div_iff₀ (hn0 _)]
    have := hMr (ψ k)
    have e : ((φ (ψ k) : ℕ) : ℝ)⁻¹ * φ (ψ k) = 1 := inv_mul_cancel₀ (hn0 _).ne'
    push_cast
    nlinarith
  have hτ2 : τ ≤ 2 := csInf_le ⟨_, fvg_ex_tau_bdd z a r⟩ (mem_union_right _ rfl)
  have hτ := fvg_ex_tau_le z a r (u := T') (max_le hTa (by linarith))
    (by linarith) (fun s hs => hcV s ⟨by linarith [hs.1], hs.2⟩)
  linarith

end Tau

section Up

variable {f : fvx_E 2} {D : Set ℝ} {S : Set (ℝ × ℝ)} {Xs : ℕ → Seq}

lemma fvg_mx_tau_ub (hR : fvg_Reg (fvg_path f) D S) (hRat : ∀ q : ℚ, (q : ℝ) ∈ D)
    (hS : ∀ a ∈ D, ∀ r ∈ D, 0 < a → a < 2 → 0 < r → r < 2 → (a, r) ∈ S)
    (hmk : ∀ w : ℝ × ℝ × ℝ, fvt_WinOK w → 2 * (1 - w.1) ∈ D → 2 * (1 - w.2.1) ∈ D →
      2 * (1 - w.2.2) ∈ D →
      Tendsto (fun n => fvt_flexMark n (Xs n) w) atTop (𝓝 (fvt_contMark (fvg_R f) w)))
    {a r : ℝ} (ha : a ∈ D) (hr : r ∈ D) (ha0 : 0 < a) (ha2 : a < 2) (hr0 : 0 < r) (hr2 : r < 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ i : ℕ, TauCand n a r (Xs n) i ∧
      (i : ℝ) / n < fvg_tau (fvg_path f) 2 a r + ε := by
  set z := fvg_path f
  set τ := fvg_tau z 2 a r
  have hτ2 : τ < 2 := fvg_mx_tau_lt2 hR ha2 hr2
  obtain ⟨hτm, hτc⟩ := fvg_ex_tau_mem hR.cont hr0.le hτ2
  have hτa := (le_max_left a r).trans hτm
  have hτr := (le_max_right a r).trans hτm
  set ε' := min ε ((2 - τ) / 2)
  have hε'1 : ε' ≤ ε := min_le_left _ _
  have hε'2 : ε' ≤ (2 - τ) / 2 := min_le_right _ _
  obtain ⟨t', ht', hrec⟩ := hR.recTau (a, r) (hS a ha r hr ha0 ha2 hr0 hr2) hτ2 ε'
    (lt_min hε (by linarith))
  simp only at ht' hrec
  have ht'2 : t' < 2 := by linarith [ht'.2]
  have hlt : ∀ s ∈ Icc (τ - r) τ, (z t').1 < (z s).1 ∧ (z t').2 < (z s).2 := fun s hs => by
    have h1 := hrec τ ⟨le_rfl, ht'.1⟩
    have h2 := Prod.le_def.mp (hτc s hs)
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hcone : fvg_Cone z (τ - r) t' := by
    intro s hs
    rcases le_or_gt s τ with h | h
    · have := hlt s ⟨hs.1, h⟩; exact Prod.le_def.mpr ⟨this.1.le, this.2.le⟩
    · rcases hs.2.lt_or_eq with h' | h'
      · have := hrec s ⟨h.le, h'⟩; exact Prod.le_def.mpr ⟨this.1.le, this.2.le⟩
      · rw [h']
  have hτr0 : 0 ≤ τ - r := by linarith
  have hct : fvg_IsCT z t' := ⟨by linarith [ht'.1], τ - r, hτr0, by linarith [ht'.1], hcone⟩
  have hvle : fvg_v z t' ≤ τ - r := fvg_mx_v_le hτr0 (by linarith [ht'.1]) hcone
  have hv0 : 0 < fvg_v z t' := by
    by_contra h
    push Not at h
    have h0 : fvg_v z t' = 0 := le_antisymm h (fvg_mx_v_lt hct).2
    have := Prod.le_def.mp (fvg_mx_cone_v hR.cont hct 0 ⟨h0.le, by linarith [ht'.1]⟩)
    rw [hR.zero] at this
    have hp := hR.pos t' ⟨by linarith [ht'.1], ht'2⟩
    exact absurd this.1 (not_le.2 hp.1)
  have hvlt : fvg_v z t' < τ - r := by
    rcases hvle.lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨β, hβ⟩ := fvg_mx_crd_of_pr (fvg_mx_pr_v hR.cont hct hv0)
      rw [h] at hβ
      have := hlt (τ - r) ⟨le_rfl, by linarith⟩
      cases β
      · have hβ' : (z (τ - r)).2 = (z t').2 := hβ
        linarith [this.2]
      · have hβ' : (z (τ - r)).1 = (z t').1 := hβ
        linarith [this.1]
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hv0
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn hvlt
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn ht'.2
  have hc2' : (c : ℝ) < 2 := by linarith
  have hPt : fvg_mx_P z b c x t' := ⟨hct, hb2, hc1, hx1.le, by linarith [ht'.1]⟩
  obtain ⟨T, hPT, hmaxT, -, -⟩ := fvg_mx_max hR (hRat b) (hRat c) (hRat x) (by exact_mod_cast hb1)
    (by linarith) (by linarith [ht'.1]) hc2'
  have htT : t' ≤ T := hmaxT t' hPt
  set η := min (t' - τ) (t' - r - x)
  have hη1 : η ≤ t' - τ := min_le_left _ _
  have hη2 : η ≤ t' - r - x := min_le_right _ _
  have hη : 0 < η := lt_min (by linarith [ht'.1]) (by linarith [ht'.1])
  filter_upwards [fvg_mx_mark hR Xs hmk (hRat b) (hRat c) (hRat x) (by exact_mod_cast hb1)
    (by linarith) (by linarith [ht'.1]) hc2' hPT hmaxT hη, eventually_ge_atTop 1] with n hA hn1
  obtain ⟨m, i, ⟨hm1, hmi, hi2, hF, hphi, k1, k2, k3, k4⟩, hi⟩ := hA
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hi0 : 0 ≤ i := by omega
  have hcastZ : ((i.toNat : ℕ) : ℤ) = i := Int.toNat_of_nonneg hi0
  have hcast : ((i.toNat : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast hcastZ
  have hia : τ < (i : ℝ) / n := by linarith
  have hia' : τ * n < i := (lt_div_iff₀ hn0).1 hia
  have hir : (r + x) * n < i := (lt_div_iff₀ hn0).1 (by linarith)
  refine ⟨i.toNat, ⟨?_, ?_, ?_, m, ?_, ?_⟩, ?_⟩
  · rw [hcast]; nlinarith
  · omega
  · rw [hcastZ]; exact hF
  · rw [hcastZ]; exact hphi
  · rw [hcast]; nlinarith
  · rw [hcast]
    have : (i : ℝ) / n < c := (div_lt_iff₀ hn0).2 k4
    linarith

end Up

/-- **Theorem 1.2, assertion 5** (convergence of the first times). -/
theorem fvg_item5 (f : fvx_E 2) {D : Set ℝ} {S : Set (ℝ × ℝ)} {Q : Set ℝ}
    (hR : fvg_Reg (fvg_path f) D S) (hQD : Q ⊆ D) (hRat : ∀ q : ℚ, (q : ℝ) ∈ D)
    (hS : ∀ a ∈ D, ∀ r ∈ D, 0 < a → a < 2 → 0 < r → r < 2 → (a, r) ∈ S)
    (Xs : ℕ → Seq) (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
      dist (fvg_Zn n (Xs n) t) (fvg_path f t) < ε)
    (hmk : ∀ w : ℝ × ℝ × ℝ, fvt_WinOK w → 2 * (1 - w.1) ∈ D → 2 * (1 - w.2.1) ∈ D →
      2 * (1 - w.2.2) ∈ D →
      Tendsto (fun n => fvt_flexMark n (Xs n) w) atTop (𝓝 (fvt_contMark (fvg_R f) w))) :
    ∀ a r : ℝ, a ∈ Q → r ∈ Q → a ∈ Ioo (0 : ℝ) 2 → r ∈ Ioo (0 : ℝ) 2 →
      Tendsto (fun n => tauDisc n a r (Xs n)) atTop
        (𝓝 ((fvg_tau (fvg_path f) 2 a r : ℝ) : EReal)) ∧
      fvg_tau (fvg_path f) 2 a r < 2 := by
  intro a r ha hr ha' hr'
  refine ⟨?_, fvg_mx_tau_lt2 hR ha'.2 hr'.2⟩
  set τ := fvg_tau (fvg_path f) 2 a r
  have ub := fun ε (hε : 0 < ε) => fvg_mx_tau_ub hR hRat hS hmk (hQD ha) (hQD hr) ha'.1 ha'.2
    hr'.1 hr'.2 hε
  have lb := fun ε (hε : 0 < ε) => fvg_mx_tau_lb hR hW hconv ha'.1 hr'.1 hε
  set g : ℕ → ℝ := fun n => ((sInf {i : ℕ | TauCand n a r (Xs n) i} : ℕ) : ℝ) / n
  have key : ∀ n (i : ℕ), TauCand n a r (Xs n) i →
      tauDisc n a r (Xs n) = ((g n : ℝ) : EReal) ∧
      TauCand n a r (Xs n) (sInf {i : ℕ | TauCand n a r (Xs n) i}) ∧
      sInf {i : ℕ | TauCand n a r (Xs n) i} ≤ i := by
    intro n i hi
    have hmem : sInf {i : ℕ | TauCand n a r (Xs n) i} ∈ {i : ℕ | TauCand n a r (Xs n) i} :=
      Nat.sInf_mem ⟨i, hi⟩
    have hle : ∀ j, TauCand n a r (Xs n) j → sInf {i : ℕ | TauCand n a r (Xs n) i} ≤ j :=
      fun j hj => Nat.sInf_le hj
    have heq := fve_ep_tauIdx_eq hmem hle
    refine ⟨?_, hmem, hle i hi⟩
    unfold tauDisc
    rw [heq]
    simp [g]
  have hg : Tendsto g atTop (𝓝 τ) := Metric.tendsto_nhds.2 fun ε hε => by
    filter_upwards [ub (ε / 2) (half_pos hε), lb (ε / 2) (half_pos hε)] with n hu hl
    obtain ⟨i, hi, hilt⟩ := hu
    obtain ⟨-, hmem, hle⟩ := key n i hi
    have h1 := hl _ hmem
    have h2 : ((sInf {i : ℕ | TauCand n a r (Xs n) i} : ℕ) : ℝ) / n ≤ (i : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)
    rw [Real.dist_eq, abs_lt]
    constructor <;> simp only [g] <;> linarith
  have hev : ∀ᶠ n in atTop, tauDisc n a r (Xs n) = ((g n : ℝ) : EReal) := by
    filter_upwards [ub 1 one_pos] with n hu
    obtain ⟨i, hi, -⟩ := hu
    exact (key n i hi).1
  exact (EReal.tendsto_coe.2 hg).congr' (hev.mono fun n h => h.symm)

end FV
