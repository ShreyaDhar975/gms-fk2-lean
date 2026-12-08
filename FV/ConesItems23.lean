import FV.ConesMax
import FV.ConesStab
import FV.ConesDisc

/-!
# FV §16: assertions 2 and 3 of Theorem 1.2, and the full `fvg_Items`

Source: `source/finite_volume_proof_reviewed.tex` l.5766–5868.

* `fvg_i2_stab`: assertion 3 and the forward half of assertion 2 (`fvg_stab` along `n_j`;
  discrete directions through the discrete link `fvg_disc_link`).
* `fvg_i2_conv`: the converse half of assertion 2 (diagonal sequence of discrete first times
  `τ_{N_k}^{a_k,r}` with rational `a_k ↑ t`, using assertion 5).
* `fvg_item2`, `fvg_item3`, `fvg_items_of`.
-/

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

lemma fvg_i2_Tn {n : ℕ} {X : Seq} {t : ℝ} (h : t ∈ fvg_Tn n X) :
    1 ≤ n ∧ t ∈ Icc (0 : ℝ) 2 := by
  obtain ⟨i, hi1, hi2, -, rfl⟩ := h
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have h2 : (i : ℝ) ≤ 2 * n := by exact_mod_cast hi2
  refine ⟨hn, div_nonneg (by linarith) hn0.le, ?_⟩
  rw [div_le_iff₀ hn0]; linarith

lemma fvg_i2_ddir {n : ℕ} {X : Seq} (hE : X ∈ EmptyEvent n) (hX : ∀ k, Y X k ≠ .flex) {t : ℝ}
    (ht : t ∈ fvg_Tn n X) {b : Burger} (hb : fvg_DDir n X t b) :
    crd b (fvg_Zn n X (fvg_v (fvg_Zn n X) t)) = crd b (fvg_Zn n X t) := by
  obtain ⟨i', hi1, hi2, -, rfl⟩ := ht
  obtain ⟨i, m, hti, hF, hM, hmb⟩ := hb
  have hn : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hii : (i : ℝ) = i' := by
    have := hti; rw [div_left_inj₀ hn0.ne'] at this; linarith
  have hii' : i = (i' : ℤ) := by exact_mod_cast hii
  subst hii'
  have hm1 := fve_ep_internal hE (by exact_mod_cast hi1) (by exact_mod_cast hi2) hM
  obtain ⟨-, hv, hc⟩ := fvg_disc_link hn hX (by omega) hM hF hmb
  rw [Int.cast_natCast] at hv hc
  rw [hv]; exact hc

/-- Assertion 3 and the forward half of assertion 2. -/
lemma fvg_i2_stab (f : fvx_E 2) {D : Set ℝ} {S : Set (ℝ × ℝ)}
    (hR : fvg_Reg (fvg_path f) D S)
    (Xs : ℕ → Seq) (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
      dist (fvg_Zn n (Xs n) t) (fvg_path f t) < ε)
    {nj : ℕ → ℕ} {tj : ℕ → ℝ} {t : ℝ} (hG : fvg_GoodSeq Xs nj tj t) :
    t ∈ Ioc (0 : ℝ) 2 ∧ fvg_IsCT (fvg_path f) t ∧
      Tendsto (fun j => fvg_v (fvg_Zn (nj j) (Xs (nj j))) (tj j)) atTop
        (𝓝 (fvg_v (fvg_path f) t)) ∧
      Tendsto (fun j => fvg_u (fvg_Zn (nj j) (Xs (nj j))) (tj j)) atTop
        (𝓝 (fvg_u (fvg_path f) t)) ∧
      ∀ᶠ j in atTop, ∀ b, fvg_DDir (nj j) (Xs (nj j)) (tj j) b → fvg_Dir (fvg_path f) t b := by
  obtain ⟨hmono, hT, htt, δ, hδ, hgap⟩ := hG
  have hn := fun j => (fvg_i2_Tn (hT j)).1
  obtain ⟨h1, h2, h3, h4, h5⟩ := fvg_stab hR (zj := fun j => fvg_Zn (nj j) (Xs (nj j)))
    (fun j => fvg_Zn_cont _ _) (fun j => fvg_Zn_zero (hn j) _)
    (fun ε hε => hmono.tendsto_atTop.eventually (hconv ε hε)) (fun j => (fvg_i2_Tn (hT j)).2)
    htt hδ hgap
  exact ⟨h1, h2, h3, h4, h5.mono fun j hj b hb => hj b (fvg_i2_ddir (hW _).1 (hW _).2 (hT j) hb)⟩

lemma fvg_i2_near {Xs : ℕ → Seq} {a r τ : ℝ}
    (h : Tendsto (fun n => tauDisc n a r (Xs n)) atTop (𝓝 ((τ : ℝ) : EReal)))
    {ε : ℝ} (hε : 0 < ε) (hr : 0 < r) (M : ℕ) :
    ∃ n, M ≤ n ∧ 4 ≤ (n : ℝ) * r ∧ ∃ ι : ℕ, TauCand n a r (Xs n) ι ∧ |(ι : ℝ) / n - τ| < ε := by
  have hI : Ioo ((τ - ε : ℝ) : EReal) ((τ + ε : ℝ) : EReal) ∈ 𝓝 ((τ : ℝ) : EReal) :=
    Ioo_mem_nhds (EReal.coe_lt_coe_iff.2 (by linarith)) (EReal.coe_lt_coe_iff.2 (by linarith))
  have hev : ∀ᶠ n in atTop, tauDisc n a r (Xs n) ∈ Ioo ((τ - ε : ℝ) : EReal) ((τ + ε : ℝ) : EReal) :=
    h hI
  obtain ⟨n, ⟨hlo, hhi⟩, hM, h4⟩ := (hev.and ((eventually_ge_atTop M).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 / r)))).exists
  refine ⟨n, hM, (div_le_iff₀ hr).1 h4, ?_⟩
  have hex : ∃ i, TauCand n a r (Xs n) i := by
    by_contra hne
    push Not at hne
    have htop := fve_ep_tauIdx_eq_top hne
    have : tauDisc n a r (Xs n) = ⊤ := by unfold tauDisc; simp [htop]
    rw [this] at hhi
    exact absurd hhi (not_lt.2 le_top)
  have hmem : sInf {i : ℕ | TauCand n a r (Xs n) i} ∈ {i : ℕ | TauCand n a r (Xs n) i} :=
    Nat.sInf_mem hex
  have heq := fve_ep_tauIdx_eq hmem (fun j hj => Nat.sInf_le hj)
  have hval : tauDisc n a r (Xs n) =
      ((((sInf {i : ℕ | TauCand n a r (Xs n) i} : ℕ) : ℝ) / n : ℝ) : EReal) := by
    unfold tauDisc; rw [heq]; simp
  rw [hval, EReal.coe_lt_coe_iff] at hlo hhi
  exact ⟨_, hmem, abs_lt.2 ⟨by linarith, by linarith⟩⟩

lemma fvg_i2_cand {n : ℕ} {X : Seq} (hE : X ∈ EmptyEvent n) (hX : ∀ k, Y X k ≠ .flex)
    {a r : ℝ} (ha : 0 < a) (hn : 1 ≤ n) (h4 : 4 ≤ (n : ℝ) * r) {ι : ℕ}
    (hι : TauCand n a r X ι) :
    ((ι : ℝ) - 1) / n ∈ fvg_Tn n X ∧
      r / 2 ≤ ((ι : ℝ) - 1) / n - fvg_v (fvg_Zn n X) (((ι : ℝ) - 1) / n) := by
  obtain ⟨h1, h2, hF, m, hm, hmr⟩ := hι
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hι1 : 1 ≤ ι := by
    have h0 : (0 : ℝ) < ι := lt_of_lt_of_le (mul_pos hn0 ha) h1
    have : 0 < ι := by exact_mod_cast h0
    omega
  refine ⟨⟨ι, hι1, by exact_mod_cast h2, hF, rfl⟩, ?_⟩
  have hM := fve_ep_phi_flex hF hm
  have hm1 := fve_ep_internal hE (by exact_mod_cast hι1) (by exact_mod_cast h2) hM
  obtain ⟨b, hb⟩ := fve_ep_isMatch_left hM
  have hv := (fvg_disc_link hn hX (by omega) hM hF hb).2.1
  rw [Int.cast_natCast] at hv
  rw [hv, ← sub_div, le_div_iff₀ hn0]
  linarith

/-- The converse half of assertion 2. -/
lemma fvg_i2_conv (f : fvx_E 2) {D : Set ℝ} {S : Set (ℝ × ℝ)} {Q : Set ℝ}
    (hR : fvg_Reg (fvg_path f) D S) (hQD : Q ⊆ D) (hRat : ∀ q : ℚ, (q : ℝ) ∈ D)
    (hS : ∀ a ∈ D, ∀ r ∈ D, 0 < a → a < 2 → 0 < r → r < 2 → (a, r) ∈ S) (hQ : Dense Q)
    (Xs : ℕ → Seq) (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
      dist (fvg_Zn n (Xs n) t) (fvg_path f t) < ε)
    (hmk : ∀ w : ℝ × ℝ × ℝ, fvt_WinOK w → 2 * (1 - w.1) ∈ D → 2 * (1 - w.2.1) ∈ D →
      2 * (1 - w.2.2) ∈ D →
      Tendsto (fun n => fvt_flexMark n (Xs n) w) atTop (𝓝 (fvt_contMark (fvg_R f) w)))
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 2) (hct : fvg_IsCT (fvg_path f) t ∨ t = 2) :
    ∃ nj tj, fvg_GoodSeq Xs nj tj t := by
  have h5 := fvg_item5 f hR hQD hRat hS Xs hW hconv hmk
  set z := fvg_path f with hz
  obtain ⟨s0, hs0, hs0t, hc0⟩ : ∃ s0, 0 ≤ s0 ∧ s0 < t ∧ fvg_Cone z s0 t := by
    rcases hct with ⟨-, h⟩ | rfl
    · exact h
    · refine ⟨0, le_rfl, two_pos, fun x hx => ?_⟩
      rw [hR.two]
      rcases hx.1.lt_or_eq with h | rfl
      · rcases hx.2.lt_or_eq with h' | rfl
        · exact Prod.le_def.2 ⟨(hR.pos x ⟨h, h'⟩).1.le, (hR.pos x ⟨h, h'⟩).2.le⟩
        · rw [hR.two]
      · rw [hR.zero]
  obtain ⟨r, hrQ, hr0, hrt⟩ := hQ.exists_between (sub_pos.2 hs0t)
  have hr2 : r < 2 := by linarith [ht.2]
  have hcr : fvg_Cone z (t - r) t := fun x hx => hc0 x ⟨by linarith [hx.1], hx.2⟩
  have hA : ∀ k : ℕ, ∃ a ∈ Q, max r (t - 1 / ((k : ℝ) + 1)) < a ∧ a < t := fun k =>
    by
      obtain ⟨a, haQ, h1, h2⟩ := hQ.exists_between (max_lt (by linarith)
        (by have : 0 < 1 / ((k : ℝ) + 1) := by positivity
            linarith) : max r (t - 1 / ((k : ℝ) + 1)) < t)
      exact ⟨a, haQ, h1, h2⟩
  choose A hAQ hA1 hA2 using hA
  have hAr : ∀ k, r < A k := fun k => (le_max_left _ _).trans_lt (hA1 k)
  have hAt : ∀ k : ℕ, t - 1 / ((k : ℝ) + 1) < A k := fun k => (le_max_right _ _).trans_lt (hA1 k)
  have hA0 : ∀ k, A k ∈ Ioo (0 : ℝ) 2 := fun k => ⟨hr0.trans (hAr k), (hA2 k).trans_le ht.2⟩
  have hτ : ∀ k, A k ≤ fvg_tau z 2 (A k) r ∧ fvg_tau z 2 (A k) r ≤ t := fun k => by
    refine ⟨?_, fvg_ex_tau_le z (A k) r (max_le (hA2 k).le ((hAr k).trans (hA2 k)).le) ht.2 hcr⟩
    have := fvg_ex_tau_ge z (A k) r
    rwa [max_eq_left (hAr k).le, min_eq_left (hA0 k).2.le] at this
  have hnear : ∀ k M : ℕ, ∃ n, (M ≤ n ∧ k + 1 ≤ n) ∧ 4 ≤ (n : ℝ) * r ∧ ∃ ι : ℕ,
      TauCand n (A k) r (Xs n) ι ∧ |(ι : ℝ) / n - fvg_tau z 2 (A k) r| < 1 / ((k : ℝ) + 1) := by
    intro k M
    obtain ⟨n, hn, h4, hι⟩ := fvg_i2_near (h5 (A k) r (hAQ k) hrQ (hA0 k) ⟨hr0, hr2⟩).1
      (ε := 1 / ((k : ℝ) + 1)) (by positivity) hr0 (max M (k + 1))
    exact ⟨n, ⟨le_of_max_le_left hn, le_of_max_le_right hn⟩, h4, hι⟩
  choose g hg1 hg4 ι hι hιd using hnear
  let Mk : ℕ → ℕ := fun k => Nat.rec (motive := fun _ => ℕ) 0 (fun k m => g k m + 1) k
  have hMk : ∀ k, Mk (k + 1) = g k (Mk k) + 1 := fun k => rfl
  set N : ℕ → ℕ := fun k => g k (Mk k) with hN
  have hN1 : ∀ k, k + 1 ≤ N k := fun k => (hg1 k (Mk k)).2
  have hN0 : ∀ k, (0 : ℝ) < N k := fun k => by have := hN1 k; exact_mod_cast (by omega : 0 < N k)
  have hmono : StrictMono N := strictMono_nat_of_lt_succ fun k => by
    have h1 := (hg1 (k + 1) (Mk (k + 1))).1
    rw [hMk] at h1
    show g k (Mk k) < g (k + 1) (Mk (k + 1))
    rw [hMk]; omega
  have hC := fun k => fvg_i2_cand (hW (N k)).1 (hW (N k)).2 (hA0 k).1
    (by have := hN1 k; omega) (hg4 k (Mk k)) (hι k (Mk k))
  refine ⟨N, fun k => ((ι k (Mk k) : ℝ) - 1) / N k, hmono, fun k => (hC k).1, ?_,
    r / 2, half_pos hr0, Eventually.of_forall fun k => (hC k).2⟩
  -- convergence `t_k → t`
  have hb : ∀ k : ℕ, dist (((ι k (Mk k) : ℝ) - 1) / N k) t ≤ 3 * (1 / ((k : ℝ) + 1)) := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hNk : ((k : ℝ) + 1) ≤ N k := by exact_mod_cast hN1 k
    have h1N : 1 / (N k : ℝ) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le hk hNk
    have hd := hιd k (Mk k)
    have hτk := hτ k
    have hAk := hAt k
    have e : ((ι k (Mk k) : ℝ) - 1) / N k = (ι k (Mk k) : ℝ) / N k - 1 / N k := sub_div _ _ _
    rw [Real.dist_eq, e, abs_le]
    rw [abs_lt] at hd
    have : 0 ≤ 1 / (N k : ℝ) := by have := hN0 k; positivity
    constructor <;> linarith
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) hb ?_
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (3 : ℝ)

/-- **Theorem 1.2, assertion 2.** -/
theorem fvg_item2 (f : fvx_E 2) {D : Set ℝ} {S : Set (ℝ × ℝ)} {Q : Set ℝ}
    (hR : fvg_Reg (fvg_path f) D S) (hQD : Q ⊆ D) (hRat : ∀ q : ℚ, (q : ℝ) ∈ D)
    (hS : ∀ a ∈ D, ∀ r ∈ D, 0 < a → a < 2 → 0 < r → r < 2 → (a, r) ∈ S) (hQ : Dense Q)
    (Xs : ℕ → Seq) (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
      dist (fvg_Zn n (Xs n) t) (fvg_path f t) < ε)
    (hmk : ∀ w : ℝ × ℝ × ℝ, fvt_WinOK w → 2 * (1 - w.1) ∈ D → 2 * (1 - w.2.1) ∈ D →
      2 * (1 - w.2.2) ∈ D →
      Tendsto (fun n => fvt_flexMark n (Xs n) w) atTop (𝓝 (fvt_contMark (fvg_R f) w))) :
    ∀ t : ℝ, (t ∈ Ioc (0 : ℝ) 2 ∧ (fvg_IsCT (fvg_path f) t ∨ t = 2)) ↔
      ∃ nj tj, fvg_GoodSeq Xs nj tj t := by
  intro t
  constructor
  · rintro ⟨ht, hct⟩
    exact fvg_i2_conv f hR hQD hRat hS hQ Xs hW hconv hmk ht hct
  · rintro ⟨nj, tj, hG⟩
    obtain ⟨h1, h2, -⟩ := fvg_i2_stab f hR Xs hW hconv hG
    exact ⟨h1, Or.inl h2⟩

/-- **Theorem 1.2, assertion 3.** -/
theorem fvg_item3 (f : fvx_E 2) {D : Set ℝ} {S : Set (ℝ × ℝ)}
    (hR : fvg_Reg (fvg_path f) D S)
    (Xs : ℕ → Seq) (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
      dist (fvg_Zn n (Xs n) t) (fvg_path f t) < ε) :
    ∀ nj tj t, fvg_GoodSeq Xs nj tj t →
      Tendsto (fun j => fvg_v (fvg_Zn (nj j) (Xs (nj j))) (tj j)) atTop
        (𝓝 (fvg_v (fvg_path f) t)) ∧
      Tendsto (fun j => fvg_u (fvg_Zn (nj j) (Xs (nj j))) (tj j)) atTop
        (𝓝 (fvg_u (fvg_path f) t)) ∧
      ∀ᶠ j in atTop, ∀ b, fvg_DDir (nj j) (Xs (nj j)) (tj j) b → fvg_Dir (fvg_path f) t b :=
  fun _ _ _ hG => (fvg_i2_stab f hR Xs hW hconv hG).2.2

/-- **Theorem 1.2** for a realization: all five assertions. -/
theorem fvg_items_of (f : fvx_E 2) {D : Set ℝ} {S : Set (ℝ × ℝ)} {Q : Set ℝ}
    (hR : fvg_Reg (fvg_path f) D S) (hQD : Q ⊆ D) (hRat : ∀ q : ℚ, (q : ℝ) ∈ D)
    (hS : ∀ a ∈ D, ∀ r ∈ D, 0 < a → a < 2 → 0 < r → r < 2 → (a, r) ∈ S) (hQ : Dense Q)
    (Xs : ℕ → Seq) (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hconv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 2,
      dist (fvg_Zn n (Xs n) t) (fvg_path f t) < ε)
    (hmk : ∀ w : ℝ × ℝ × ℝ, fvt_WinOK w → 2 * (1 - w.1) ∈ D → 2 * (1 - w.2.1) ∈ D →
      2 * (1 - w.2.2) ∈ D →
      Tendsto (fun n => fvt_flexMark n (Xs n) w) atTop (𝓝 (fvt_contMark (fvg_R f) w))) :
    fvg_Items Q Xs (fvg_path f) :=
  ⟨hconv, fvg_item2 f hR hQD hRat hS hQ Xs hW hconv hmk, fvg_item3 f hR Xs hW hconv,
    (fvg_items45 f hR hQD hRat hS Xs hW hconv hmk).1,
    (fvg_items45 f hR hQD hRat hS Xs hW hconv hmk).2⟩

end FV
