import FV.BulkWeightAn

/-!
# FV §14, eq. `bulk-local-weight` (l.4920–4950)

`K_{α,b}(r,d) = α^{-3/2} g_{b/(8√α)}(r/α, d/√α)` for `r > 0`, `0` otherwise (`fvf_K`), and
`N^{3/2} P[A_N^ℓ | X_{-ρ} ⋯ X_{-1}] = K_{α,b}(1 - ρ/N, (C_ρ - ℓ)/√N) + o(1)` uniformly over the
histories of Lemma 49 (`fvf_bulk_local_weight_of`, abstract kernel `G`, and
`fvf_bulk_local_weight`, with `G = fvb_gcut` and Result 15 `renewal_cutoff_LLT'`).
-/

open Sheffield Sheffield.Proved MeasureTheory ProbabilityTheory Filter Topology Set
open GMS.XA GMS.FK2
open scoped Classical ENNReal NNReal

noncomputable section

namespace FV

open GMS GMS.PS

/-- The bulk kernel `K_{α,b}` (eq. `bulk-kernel`), for a kernel `G a (s,v) = g_a(s,v)`. -/
def fvf_K (G : ℝ → ℝ × ℝ → ℝ) (α b r d : ℝ) : ℝ :=
  if 0 < r then α ^ (-(3 / 2 : ℝ)) * G (b / (8 * Real.sqrt α)) (r / α, d / Real.sqrt α) else 0

lemma fvf_w_K_eq (G : ℝ → ℝ × ℝ → ℝ) {α b r d : ℝ} (hα : 0 < α) (hr : 0 < r) :
    fvf_K G α b r d = (Real.sqrt α)⁻¹ ^ 3 *
      G (b * (Real.sqrt α)⁻¹ / 8) (r * ((Real.sqrt α)⁻¹) ^ 2, d * (Real.sqrt α)⁻¹) := by
  have hq : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  unfold fvf_K
  rw [if_pos hr]
  have h1 : α ^ (-(3 / 2 : ℝ)) = (Real.sqrt α)⁻¹ ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hα.le, ← Real.rpow_natCast, ← Real.rpow_mul hα.le]
    norm_num
  have h2 : ((Real.sqrt α)⁻¹) ^ 2 = α⁻¹ := by rw [inv_pow, Real.sq_sqrt hα.le]
  rw [h1, h2]
  congr 2 <;> ring

/-- The LLT conclusion of Result 15 for a kernel `G` (`renewal_cutoff_LLT'` has this form with
`G = fvb_gcut p P₂ W`). -/
def fvf_w_LLT (p : unitInterval) (G : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∀ S V B : ℝ, ∀ᶠ m : ℕ in atTop, ∀ (k : ℕ) (l : ℤ) (a : ℕ), 1 ≤ k →
    Even ((k : ℤ) + l + m) → (k : ℝ) / (m : ℝ) ^ 2 ≤ S → |(l : ℝ)| / m ≤ V → (a : ℝ) / m ≤ B →
      |(m : ℝ) ^ 3 * (mu p {X | JH X m = k ∧ LH X m = l ∧ NC X (JH X m) ≤ a}).toReal -
        G ((a : ℝ) / m) ((k : ℝ) / (m : ℝ) ^ 2, (l : ℝ) / m)| < ε

set_option maxHeartbeats 1600000 in
/-- **eq. `bulk-local-weight`**, for an abstract kernel `G` satisfying the LLT, regularity on the
relevant compact box, and vanishing for `v > a`. -/
theorem fvf_bulk_local_weight_of {p : unitInterval} {G : ℝ → ℝ × ℝ → ℝ} {t R b α ν : ℝ}
    (hα : 0 < α) (hb : 0 < b) (ht : 1 / 2 ≤ t) (hν : ν < 1 / 2)
    (hLLT : fvf_w_LLT p G)
    (hreg : fvf_w_Reg G (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4)
      (2 * ((Real.sqrt α)⁻¹) ^ 2) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹))
    (hvan : ∀ a s v : ℝ, 0 < s → a < v → G a (s, v) = 0) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (x : List Sym) (ℓ : ℕ), r < N →
      (∀ X ∈ fvf_cyl r x, fvf_ShieldHyp N t R b α ν r X) → mu p (fvf_cyl r x) ≠ 0 →
      (ℓ : ℝ) ≤ b⁻¹ * Real.sqrt N → N % 2 = (ℓ + 1) % 2 →
      |(N : ℝ) ^ (3 / 2 : ℝ) *
          ((mu p (fvf_A N ℓ t R b α ν ∩ fvf_cyl r x)).toReal / (mu p (fvf_cyl r x)).toReal) -
        fvf_K G α b (1 - r / N) (((fvf_c x : ℝ) - ℓ) / Real.sqrt N)| < ε := by
  intro ε hε
  set q := Real.sqrt α with hqdef
  have hq : 0 < q := Real.sqrt_pos.2 hα
  set c := q⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 hq
  set D := b + b⁻¹ with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨η, hη, happ⟩ := fvf_w_approx hc hb hD0 hreg ε hε
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 (hLLT η hη (c ^ 2) (D * c) (b * c / 8))
  filter_upwards [fvf_w_lam hα hν η hη, fvf_w_beta hb η hη, eventually_ge_atTop 1,
    eventually_ge_atTop ⌈((M0 : ℝ) / q) ^ 2⌉₊] with N hlam hbeta hN1 hNM
  intro r x ℓ hrN hx hcyl hℓ hpar
  obtain ⟨X, hX⟩ := nonempty_of_measure_ne_zero hcyl
  obtain ⟨hHk, hr1, -, hrpar⟩ := fvf_w_hist ht hrN (hx X hX)
  have hWX := fvf_W_cyl hX
  have hF : (fvf_F X r : ℝ) ≤ 2 * (N : ℝ) ^ ν := (hx X hX).2.2.2.2
  have ho : fvf_o x = fvf_k N α + fvf_F X r + 1 := by
    rw [← hHk]; simp only [fvf_o, fvf_H, fvf_F, hWX]
  have hcx : fvf_c x = fvf_C X r := by simp only [fvf_c, fvf_C, hWX]
  rw [fvf_bulk_shield p x hb hN1 ht hrN hx, ENNReal.toReal_mul,
    mul_div_cancel_left₀ _ (ENNReal.toReal_ne_zero.2 ⟨hcyl, measure_ne_top _ _⟩)]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have hrN' : (r : ℝ) < N := by exact_mod_cast hrN
  have hu0 : 0 < 1 - (r : ℝ) / N := by rw [sub_pos, div_lt_one hNpos]; exact hrN'
  rw [fvf_w_K_eq G hα hu0]
  rw [← hqdef, ← hcdef]
  have hB1 : (fvf_B N b : ℝ) ≤ b * Real.sqrt N / 8 := Nat.floor_le (by positivity)
  have hB2 : b * Real.sqrt N / 8 < fvf_B N b + 1 := Nat.lt_floor_add_one _
  by_cases hcB : (fvf_c x : ℤ) - ℓ ≤ fvf_B N b
  swap
  · -- the event is empty and the kernel vanishes
    have h0 : {X : Seq | JH X (fvf_o x) = N - r ∧ LH X (fvf_o x) = (fvf_c x : ℤ) - ℓ ∧
        NC X (JH X (fvf_o x)) ≤ fvf_B N b} = ∅ := by
      ext Y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h1, h2⟩
      have := fvf_w_LH_le Y (fvf_o x)
      omega
    have hcB' : (fvf_B N b : ℝ) + 1 ≤ (fvf_c x : ℝ) - ℓ := by
      have : (fvf_B N b : ℤ) + 1 ≤ (fvf_c x : ℤ) - ℓ := by omega
      exact_mod_cast this
    have hv : b * c / 8 < ((fvf_c x : ℝ) - ℓ) / Real.sqrt N * c := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hsN]
      nlinarith
    rw [h0, hvan _ _ _ (by positivity) hv]
    simp [hε]
  -- the main case
  set o := fvf_o x with hodef
  set F := fvf_F X r
  set k := fvf_k N α
  have hk : Real.sqrt (α * N) = q * Real.sqrt N := Real.sqrt_mul hα.le _
  have hk2 : q * Real.sqrt N < k + 1 := by rw [← hk]; exact Nat.lt_floor_add_one _
  have hoR : (o : ℝ) = k + F + 1 := by rw [ho]; push_cast; ring
  have hFn : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have hoq : q * Real.sqrt N < o := by rw [hoR]; linarith
  have ho0 : (0 : ℝ) < o := lt_trans (by positivity) hoq
  have hoN : (N : ℝ) * q ^ 2 ≤ (o : ℝ) ^ 2 := by
    have : (q * Real.sqrt N) ^ 2 = N * q ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hNpos.le]; ring
    rw [← this]; exact pow_le_pow_left₀ (by positivity) hoq.le 2
  -- `o ≥ M0`
  have hoM : M0 ≤ o := by
    have h1 : ((M0 : ℝ) / q) ^ 2 ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hNM)
    have h2 : (M0 : ℝ) / q ≤ Real.sqrt N := Real.le_sqrt_of_sq_le h1
    have h3 : (M0 : ℝ) ≤ q * Real.sqrt N := by rwa [div_le_iff₀ hq, mul_comm] at h2
    exact_mod_cast h3.trans hoq.le
  -- the cheeseburger displacement
  have hcl : |(fvf_c x : ℝ) - ℓ| ≤ D * Real.sqrt N := by
    have hcB' : (fvf_c x : ℝ) - ℓ ≤ fvf_B N b := by exact_mod_cast hcB
    have hbinv : 0 < b⁻¹ := inv_pos.2 hb
    rw [abs_le]; constructor
    · have : (0 : ℝ) ≤ fvf_c x := Nat.cast_nonneg _
      nlinarith
    · nlinarith
  have hrN'' : r ≤ N := hrN.le
  have hy := hM0 o hoM (N - r) ((fvf_c x : ℤ) - ℓ) (fvf_B N b) (by omega)
    (by
      rw [Int.even_iff]
      have hC := hcx
      push_cast [hrN'']
      rw [ho, hcx]
      omega)
    (by
      rw [div_le_iff₀ (by positivity)]
      push_cast [hrN'']
      have : c ^ 2 * (o : ℝ) ^ 2 ≥ N := by
        rw [hcdef, inv_pow]
        rw [ge_iff_le, ← div_le_iff₀' (by positivity), div_eq_mul_inv, inv_inv]
        linarith
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      linarith)
    (by
      push_cast
      rw [div_le_iff₀ ho0]
      calc |(fvf_c x : ℝ) - ℓ| ≤ D * Real.sqrt N := hcl
        _ = D * c * (q * Real.sqrt N) := by rw [hcdef]; field_simp
        _ ≤ D * c * o := by gcongr)
    (by
      rw [div_le_iff₀ ho0]
      calc (fvf_B N b : ℝ) ≤ b * Real.sqrt N / 8 := hB1
        _ = b * c / 8 * (q * Real.sqrt N) := by rw [hcdef]; field_simp
        _ ≤ b * c / 8 * o := by gcongr)
  have hlam' := hlam F hF
  have hoeq : ((k + F + 1 : ℕ) : ℝ) = o := by rw [hoR]; push_cast; ring
  rw [hoeq] at hlam'
  have hw : |((fvf_c x : ℝ) - ℓ) / Real.sqrt N| ≤ D := by
    rw [abs_div, abs_of_pos hsN, div_le_iff₀ hsN]; exact hcl
  have hu1 : 1 - (r : ℝ) / N ≤ 1 := by
    have : 0 ≤ (r : ℝ) / N := by positivity
    linarith
  have e1 : (fvf_B N b : ℝ) / Real.sqrt N * (Real.sqrt N / o) = (fvf_B N b : ℝ) / o := by
    field_simp
  have e2 : (1 - (r : ℝ) / N) * (Real.sqrt N / o) ^ 2 = ((N - r : ℕ) : ℝ) / (o : ℝ) ^ 2 := by
    push_cast [hrN'']
    rw [div_pow, Real.sq_sqrt hNpos.le]
    field_simp
  have e3 : ((fvf_c x : ℝ) - ℓ) / Real.sqrt N * (Real.sqrt N / o) =
      (((fvf_c x : ℤ) - ℓ : ℤ) : ℝ) / o := by
    push_cast; field_simp
  have hy' : |(o : ℝ) ^ 3 * (mu p {X | JH X o = N - r ∧ LH X o = (fvf_c x : ℤ) - ℓ ∧
      NC X (JH X o) ≤ fvf_B N b}).toReal -
      G ((fvf_B N b : ℝ) / Real.sqrt N * (Real.sqrt N / o))
        ((1 - (r : ℝ) / N) * (Real.sqrt N / o) ^ 2,
          ((fvf_c x : ℝ) - ℓ) / Real.sqrt N * (Real.sqrt N / o))| < η := by
    rw [e1, e2, e3]; exact hy
  have := happ _ _ _ _ _ hlam' hbeta hu0 hu1 hw hy'
  have e4 : (Real.sqrt N / o) ^ 3 * ((o : ℝ) ^ 3 * (mu p {X | JH X o = N - r ∧
      LH X o = (fvf_c x : ℤ) - ℓ ∧ NC X (JH X o) ≤ fvf_B N b}).toReal) =
      (N : ℝ) ^ (3 / 2 : ℝ) * (mu p {X | JH X o = N - r ∧
      LH X o = (fvf_c x : ℤ) - ℓ ∧ NC X (JH X o) ≤ fvf_B N b}).toReal := by
    have : (N : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt N ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    rw [this]; field_simp
  rw [e4] at this
  exact this

/-- **eq. `bulk-local-weight`** for the marked kernel `g_a = fvb_gcut p P₂ W a` of Result 15.
The premises `hSC … hBlu` are those of `renewal_cutoff_LLT'`. **Explicit hypothesis `hgcont`**:
boundedness and uniform continuity of `(a,s,v) ↦ g_a(s,v)` on the compact box
`[b/(16√α), b/(4√α)] × (0, 2/α] × [-2(b+b⁻¹)/√α, 2(b+b⁻¹)/√α]` (the paper's "bounded continuous
marked kernel", used to replace `o/√N` by `√α`; not proved in the library). -/
theorem fvf_bulk_local_weight (hSC : Imported.SheffieldCoupling) (hLC : Imported.LevelCross)
    (hHJ : Imported.HitJointLaw) (hDoney : Imported.DoneyLLT)
    (hFP : Imported.FirstPassageBridgePrefix) (hBlu : Imported.Blumenthal01Fin4)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / 2)
    {Ω₂ : Type} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
    (W : Fin 4 → ℝ≥0 → Ω₂ → ℝ) (hW : ∀ i, IsBrownianReal (W i) P₂)
    (hWind : iIndepFun (fun i ω => fun t => W i t ω) P₂)
    {t R b α ν : ℝ} (hα : 0 < α) (hb : 0 < b) (ht : 1 / 2 ≤ t) (hν : ν < 1 / 2)
    (hgcont : fvf_w_Reg (fvb_gcut p P₂ W) (b * (Real.sqrt α)⁻¹ / 16) (b * (Real.sqrt α)⁻¹ / 4)
      (2 * ((Real.sqrt α)⁻¹) ^ 2) (2 * (b + b⁻¹) * (Real.sqrt α)⁻¹)) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (x : List Sym) (ℓ : ℕ), r < N →
      (∀ X ∈ fvf_cyl r x, fvf_ShieldHyp N t R b α ν r X) → mu p (fvf_cyl r x) ≠ 0 →
      (ℓ : ℝ) ≤ b⁻¹ * Real.sqrt N → N % 2 = (ℓ + 1) % 2 →
      |(N : ℝ) ^ (3 / 2 : ℝ) *
          ((mu p (fvf_A N ℓ t R b α ν ∩ fvf_cyl r x)).toReal / (mu p (fvf_cyl r x)).toReal) -
        fvf_K (fvb_gcut p P₂ W) α b (1 - r / N) (((fvf_c x : ℝ) - ℓ) / Real.sqrt N)| < ε :=
  fvf_bulk_local_weight_of hα hb ht hν
    (fun ε hε S V B => renewal_cutoff_LLT' hSC hLC hHJ hDoney hFP hBlu hp0 hp1 P₂ W hW hWind
      S V B ε hε)
    hgcont (fun _ _ _ hs hav => fvf_w_gcut_van hW p hs hav)

end FV
