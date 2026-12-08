import FV.ConesItems23

open Sheffield MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace FV

open GMS GMS.PS GMS.FK2 GMS.XA

/-- A candidate with `i ≥ 1` on `E_n` satisfies `i ≥ nr` and has internal match `m ≥ 1`. -/
lemma fvg_cc_cand {n : ℕ} {X : Seq} (hE : X ∈ EmptyEvent n) {a r : ℝ} {i : ℕ}
    (h : TauCand n a r X i) (hi : 1 ≤ i) :
    ∃ m : ℤ, X i = .flex ∧ IsMatch X m i ∧ 1 ≤ m ∧ (n : ℝ) * r - 1 ≤ (i : ℝ) - m ∧
      (n : ℝ) * r ≤ i := by
  obtain ⟨-, h2, hF, m, hm, hmr⟩ := h
  have hM := fve_ep_phi_flex hF hm
  have hm1 := fve_ep_internal hE (by exact_mod_cast hi) (by exact_mod_cast h2) hM
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  exact ⟨m, hF, hM, hm1, hmr, by linarith⟩

lemma fvg_cc_two_le {n : ℕ} (hn : 1 ≤ n) {a r : ℝ} {X : Seq} (h : ∀ i, TauCand n a r X i → 2 * n ≤ i) :
    ((2 : ℝ) : EReal) ≤ tauDisc n a r X := by
  unfold tauDisc
  split_ifs with ht
  · exact le_top
  · have hle : ((2 * n : ℕ) : ℕ∞) ≤ tauIdx n a r X :=
      le_iInf₂ fun i hi => by exact_mod_cast h i hi
    have h1 : 2 * n ≤ (tauIdx n a r X).toNat := by
      have := ENat.natCast_toNat ht
      rw [← this] at hle; exact_mod_cast hle
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : (2 : ℝ) ≤ ((tauIdx n a r X).toNat : ℝ) / n := by
      rw [le_div_iff₀ hn0]; exact_mod_cast (by omega : 2 * n ≤ (tauIdx n a r X).toNat)
    exact_mod_cast h2

lemma fvg_cc_lt {n : ℕ} (_hn : 1 ≤ n) {a r c : ℝ} {X : Seq}
    (h : tauDisc n a r X < ((c : ℝ) : EReal)) :
    ∃ ι : ℕ, TauCand n a r X ι ∧ (ι : ℝ) / n < c := by
  have hex : ∃ i, TauCand n a r X i := by
    by_contra hne
    push Not at hne
    have htop := fve_ep_tauIdx_eq_top hne
    have : tauDisc n a r X = ⊤ := by unfold tauDisc; simp [htop]
    rw [this] at h
    exact absurd h (not_lt.2 le_top)
  have hmem : sInf {i : ℕ | TauCand n a r X i} ∈ {i : ℕ | TauCand n a r X i} :=
    Nat.sInf_mem hex
  have heq := fve_ep_tauIdx_eq hmem (fun j hj => Nat.sInf_le hj)
  have hval : tauDisc n a r X =
      ((((sInf {i : ℕ | TauCand n a r X i} : ℕ) : ℝ) / n : ℝ) : EReal) := by
    unfold tauDisc; rw [heq]; simp
  rw [hval, EReal.coe_lt_coe_iff] at h
  exact ⟨_, hmem, h⟩

lemma fvg_cc_tau_two (z : ℝ → ℝ × ℝ) {a r : ℝ} (h : 2 ≤ a ∨ 2 ≤ r) : fvg_tau z 2 a r = 2 := by
  refine le_antisymm (csInf_le ⟨_, fvg_ex_tau_bdd z a r⟩ (mem_union_right _ rfl)) ?_
  have := fvg_ex_tau_ge z a r
  rwa [min_eq_right (by rcases h with h | h <;> simp [h])] at this

/-- Part 1, under the hypothesis that eventually all candidates are positive indices. -/
lemma fvg_cc_part1 {Q : Set ℝ} (hQ : Dense Q) (Xs : ℕ → Seq) (z : ℝ → ℝ × ℝ)
    (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hI : fvg_Items Q Xs z) {a r : ℝ} (haQ : a ∈ Q) (hrQ : r ∈ Q) (hr : 0 < r)
    (hpos : ∀ᶠ n in atTop, ∀ i, TauCand n a r (Xs n) i → 1 ≤ i) :
    Tendsto (fun n => min (2 : EReal) (tauDisc n a r (Xs n))) atTop
      (𝓝 (min (2 : EReal) ((fvg_tau z 2 a r : ℝ) : EReal))) := by
  have h5 := hI.2.2.2.2
  have hB : ∀ a, a ∈ Q → 0 < a → a < 2 → r < 2 →
      Tendsto (fun n => min (2 : EReal) (tauDisc n a r (Xs n))) atTop
        (𝓝 (min (2 : EReal) ((fvg_tau z 2 a r : ℝ) : EReal))) := fun a haQ ha0 ha2 hr2 =>
    tendsto_const_nhds.min (h5 a r haQ hrQ ⟨ha0, ha2⟩ ⟨hr, hr2⟩).1
  by_cases h2 : 2 ≤ a ∨ 2 ≤ r
  · rw [fvg_cc_tau_two z h2]
    have h22 : min (2 : EReal) ((2 : ℝ) : EReal) = 2 := min_eq_left (le_of_eq (by norm_cast))
    rw [h22]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos, eventually_ge_atTop 1] with n hn hn1
    symm
    refine min_eq_left ?_
    have := fvg_cc_two_le hn1 (n := n) (a := a) (r := r) (X := Xs n) fun i hi => by
      obtain ⟨-, -, -, -, -, hri⟩ := fvg_cc_cand (hW n).1 hi (hn i hi)
      have h2n := hi.2.1
      have hna := hi.1
      have : (2 * n : ℝ) ≤ i := by
        rcases h2 with h | h
        · nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        · nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact_mod_cast this
    exact_mod_cast this
  push Not at h2
  obtain ⟨ha2, hr2⟩ := h2
  rcases lt_or_ge 0 a with ha0 | ha0
  · exact hB a haQ ha0 ha2 hr2
  obtain ⟨q, hqQ, hq0, hqr⟩ := hQ.exists_between hr
  have heq : fvg_tau z 2 a r = fvg_tau z 2 q r := by
    unfold fvg_tau
    rw [max_eq_right (by linarith), max_eq_right hqr.le]
  rw [heq]
  refine (hB q hqQ hq0 (by linarith) hr2).congr' ?_
  filter_upwards [hpos, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hc : TauCand n q r (Xs n) = TauCand n a r (Xs n) := by
    funext i
    apply propext
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨by nlinarith, h2, h3, h4⟩
    · intro hi
      obtain ⟨-, -, -, -, -, hri⟩ := fvg_cc_cand (hW n).1 hi (hn i hi)
      obtain ⟨-, h2, h3, h4⟩ := hi
      exact ⟨by nlinarith, h2, h3, h4⟩
  have : tauDisc n q r (Xs n) = tauDisc n a r (Xs n) := by
    unfold tauDisc tauIdx; rw [hc]
  rw [this]

/-- Part 2 core: for `r ∈ Q`, `max a (2-a) < r < 2`, eventually a flexible-order interval
`[m₀, ι] ⊂ (0, 2n)` with `m₀ ≤ (2-r)n + 1` and `rn ≤ ι`, containing `na`. -/
lemma fvg_cc_core {Q : Set ℝ} (Xs : ℕ → Seq) (z : ℝ → ℝ × ℝ)
    (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hI : fvg_Items Q Xs z) {a r : ℝ} (haQ : a ∈ Q) (ha0 : 0 < a) (ha2 : a < 2)
    (hrQ : r ∈ Q) (hra : a < r) (hra' : 2 - a < r) (hr2 : r < 2) :
    ∀ᶠ n in atTop, ∃ m0 ι : ℤ, FT (Xs n) m0 ι ∧ InNI n 0 2 m0 ι ∧
      (m0 : ℝ) ≤ a * n ∧ a * n ≤ ι ∧ (m0 : ℝ) ≤ (2 - r) * n + 1 ∧ r * n ≤ ι := by
  have hr0 : 0 < r := by linarith
  obtain ⟨hT, hτ2⟩ := hI.2.2.2.2 a r haQ hrQ ⟨ha0, ha2⟩ ⟨hr0, hr2⟩
  set τ := fvg_tau z 2 a r
  have hlt : ∀ᶠ n in atTop, tauDisc n a r (Xs n) < (((τ + 2) / 2 : ℝ) : EReal) :=
    hT (Iio_mem_nhds (EReal.coe_lt_coe_iff.2 (by linarith)))
  have hbig : ∀ᶠ n : ℕ in atTop, 1 / (a + r - 2) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hlt, hbig, eventually_ge_atTop 1] with n hn hb hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  obtain ⟨ι, hι, hιc⟩ := fvg_cc_lt hn1 hn
  have hι1 : 1 ≤ ι := by
    have : (0 : ℝ) < ι := lt_of_lt_of_le (mul_pos hn0 ha0) hι.1
    have : 0 < ι := by exact_mod_cast this
    omega
  obtain ⟨m0, hF, hM, hm1, hmr, hri⟩ := fvg_cc_cand (hW n).1 hι hι1
  have hι2 : (ι : ℝ) < 2 * n := by
    rw [div_lt_iff₀ hn0] at hιc; nlinarith
  have hpos : 0 < a + r - 2 := by linarith
  have hb' : 1 ≤ (a + r - 2) * n := by rwa [div_le_iff₀ hpos, mul_comm] at hb
  refine ⟨m0, ι, ⟨by simpa using hF, by simpa using hM⟩, ⟨by simp; exact_mod_cast hm1,
    by simpa using hι2⟩, ?_, ?_, ?_, ?_⟩ <;> (try simp only [Int.cast_natCast]) <;> nlinarith

/-- Part 2. -/
lemma fvg_cc_part2 {Q : Set ℝ} (hQ : Dense Q) (Xs : ℕ → Seq) (z : ℝ → ℝ × ℝ)
    (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hI : fvg_Items Q Xs z) {a : ℝ} (haQ : a ∈ Q) (ha0 : 0 < a) (ha2 : a < 2) :
    (∀ᶠ n in atTop, ∃ m i : ℤ, IsMaxFT n (Xs n) 0 2 m i ∧ (m : ℝ) ≤ a * n ∧ a * n ≤ i) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ m i : ℤ, IsMaxFT n (Xs n) 0 2 m i → (m : ℝ) ≤ a * n →
        a * n ≤ i → (m : ℝ) / n < ε ∧ 2 - ε < (i : ℝ) / n := by
  constructor
  · obtain ⟨r, hrQ, hr1, hr2⟩ := hQ.exists_between (max_lt ha2 (by linarith : 2 - a < 2))
    filter_upwards [fvg_cc_core Xs z hW hI haQ ha0 ha2 hrQ
      ((le_max_left _ _).trans_lt hr1) ((le_max_right _ _).trans_lt hr1) hr2]
      with n ⟨m0, ι, hF, hIn, h1, h2, _⟩
    exact maxF_exists hF hIn ⟨h1, h2⟩
  · intro ε hε
    obtain ⟨r, hrQ, hr1, hr2⟩ := hQ.exists_between
      (max_lt (max_lt ha2 (by linarith : 2 - a < 2)) (by linarith : 2 - ε / 2 < 2))
    have hra := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hr1)
    have hra' := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hr1)
    have hrε := (le_max_right _ _).trans_lt hr1
    have hbig : ∀ᶠ n : ℕ in atTop, 2 / ε < (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_gt_atTop _
    filter_upwards [fvg_cc_core Xs z hW hI haQ ha0 ha2 hrQ hra hra' hr2, hbig,
      eventually_ge_atTop 1] with n ⟨m0, ι, hF, hIn, h1, h2, h3, h4⟩ hb hn1 m i hmax hm hi
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    obtain ⟨hmm, hii⟩ := maxF_contains hF hIn ⟨h1, h2⟩ hmax ⟨hm, hi⟩
    have hmm' : (m : ℝ) ≤ m0 := by exact_mod_cast hmm
    have hii' : (ι : ℝ) ≤ i := by exact_mod_cast hii
    have hb' : 2 < n * ε := by rwa [div_lt_iff₀ hε] at hb
    constructor
    · rw [div_lt_iff₀ hn0]; nlinarith
    · rw [lt_div_iff₀ hn0]; nlinarith

/-- **Corollary `cor:cl-capped-endpoints`**, with part 1 for search starts `a > 0`. -/
theorem fvg_cap_endpoints_pos {Q : Set ℝ} (hQ : Dense Q) (Xs : ℕ → Seq) (z : ℝ → ℝ × ℝ)
    (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hI : fvg_Items Q Xs z) :
    (∀ a r : ℝ, a ∈ Q → r ∈ Q → 0 < a → 0 < r →
      Tendsto (fun n => min (2 : EReal) (tauDisc n a r (Xs n))) atTop
        (𝓝 (min (2 : EReal) ((fvg_tau z 2 a r : ℝ) : EReal)))) ∧
    (∀ a ∈ Q, 0 < a → a < 2 →
      (∀ᶠ n in atTop, ∃ m i : ℤ, IsMaxFT n (Xs n) 0 2 m i ∧ (m : ℝ) ≤ a * n ∧ a * n ≤ i) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ m i : ℤ, IsMaxFT n (Xs n) 0 2 m i → (m : ℝ) ≤ a * n →
        a * n ≤ i → (m : ℝ) / n < ε ∧ 2 - ε < (i : ℝ) / n) := by
  refine ⟨fun a r haQ hrQ ha hr => fvg_cc_part1 hQ Xs z hW hI haQ hrQ hr ?_,
    fun a haQ ha0 ha2 => fvg_cc_part2 hQ Xs z hW hI haQ ha0 ha2⟩
  filter_upwards [eventually_ge_atTop 1] with n hn1 i hi
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have : (0 : ℝ) < i := lt_of_lt_of_le (mul_pos hn0 ha) hi.1
  have : 0 < i := by exact_mod_cast this
  omega

/-- **Corollary `cor:cl-capped-endpoints`**. The search starts `a ≤ 0` need the paper's
restriction `1 ≤ i` of the discrete search, which `TauCand` does not impose; it is supplied
by the hypothesis `h0 : X_0 ≠ F` (otherwise an index `0` matched far in the past is an
eligible candidate and `τ_n^{a,r} = 0`). -/
theorem fvg_cap_endpoints {Q : Set ℝ} (hQ : Dense Q) (Xs : ℕ → Seq) (z : ℝ → ℝ × ℝ)
    (hW : ∀ n, Xs n ∈ EmptyEvent n ∧ ∀ k, Y (Xs n) k ≠ .flex)
    (hI : fvg_Items Q Xs z) (h0 : ∀ n, Xs n 0 ≠ .flex) :
    (∀ a r : ℝ, a ∈ Q → r ∈ Q → 0 < r →
      Tendsto (fun n => min (2 : EReal) (tauDisc n a r (Xs n))) atTop
        (𝓝 (min (2 : EReal) ((fvg_tau z 2 a r : ℝ) : EReal)))) ∧
    (∀ a ∈ Q, 0 < a → a < 2 →
      (∀ᶠ n in atTop, ∃ m i : ℤ, IsMaxFT n (Xs n) 0 2 m i ∧ (m : ℝ) ≤ a * n ∧ a * n ≤ i) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ m i : ℤ, IsMaxFT n (Xs n) 0 2 m i → (m : ℝ) ≤ a * n →
        a * n ≤ i → (m : ℝ) / n < ε ∧ 2 - ε < (i : ℝ) / n) := by
  refine ⟨fun a r haQ hrQ hr => fvg_cc_part1 hQ Xs z hW hI haQ hrQ hr ?_,
    (fvg_cap_endpoints_pos hQ Xs z hW hI).2⟩
  refine Eventually.of_forall fun n i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact absurd (by exact_mod_cast hi.2.2.1) (h0 n)
  · exact h

end FV
