import FV.CompletionLowerFinal

/-!
# FV result 31 (`prop:lc-lower`): the three preparatory blocks

Stage 1 (tex l.3256-3290): the fresh word after `x` read to its `(h(x) − 2U)`-th hamburger record,
in the window event `tildeE` of `GMS.FK2.corner_local_lower` with cheeseburger target
`c(x) − l + 7U` and tolerance `U`. Stage 2: a fresh block to its `U`-th hamburger record with
`L ∈ [−4U, −3U]` (so `3U ≤` cheeseburger orders `≤ 5U`) and at most `U` cheeseburgers.
Stage 3: a fresh block to its `U`-th cheeseburger record with hamburger orders in
`[H + U, H + 3U]` and at most `U` hamburgers. Here `U ≍ L` is a small multiple of `L`
(the paper's `aL`, `K₁L`, `K₂L`, `H₀L` are replaced by multiples of one unit `U`).
-/

open Sheffield MeasureTheory Set
open GMS.XA GMS.FK2
open Sheffield.Proved.VC (shiftBy)
open Sheffield.Proved.IS (DepOn)
open scoped ENNReal

noncomputable section

namespace FV

/-- Stage-2 box predicate. -/
def fve_W_P2 (U : ℕ) : ℕ → ℤ → ℕ → Prop :=
  fve_W_boxP (U ^ 2) (U ^ 2) U (-(4 * U : ℕ)) (1 * U)

/-- Stage-3 box predicate (for the swapped word). -/
def fve_W_P3 (U Hs : ℕ) : ℕ → ℤ → ℕ → Prop :=
  fve_W_boxP (U ^ 2) (U ^ 2) U (-((Hs + 2 * U : ℕ) : ℤ)) (1 * U)

def fve_W_G2 (U : ℕ) : Set Seq := fve_W_Rec U (fve_W_P2 U)

def fve_W_G3 (U Hs : ℕ) : Set Seq := swapSeq ⁻¹' fve_W_Rec U (fve_W_P3 U Hs)

def fve_W_t1 (m h1 : ℕ) (X : Seq) : ℕ := m + JH (shiftBy (-(m : ℤ)) X) h1

def fve_W_t2 (m h1 U : ℕ) (X : Seq) : ℕ :=
  fve_W_t1 m h1 X + JH (shiftBy (-(fve_W_t1 m h1 X : ℤ)) X) U

def fve_W_t3 (m h1 U : ℕ) (X : Seq) : ℕ :=
  fve_W_t2 m h1 U X + JH (swapSeq (shiftBy (-(fve_W_t2 m h1 U X : ℤ)) X)) U

def fve_W_A1 (x : List Sym) (n1 K U h1 c1 : ℕ) : Set Seq :=
  {X | X ∈ fve_S x ∧ shiftBy (-(x.length : ℤ)) X ∈ tildeE n1 K U h1 c1}

def fve_W_A2 (x : List Sym) (n1 K U h1 c1 : ℕ) : Set Seq :=
  {X | X ∈ fve_W_A1 x n1 K U h1 c1 ∧
    shiftBy (-(fve_W_t1 x.length h1 X : ℤ)) X ∈ fve_W_G2 U}

def fve_W_A3 (x : List Sym) (n1 K U h1 c1 Hs : ℕ) : Set Seq :=
  {X | X ∈ fve_W_A2 x n1 K U h1 c1 ∧
    shiftBy (-(fve_W_t2 x.length h1 U X : ℤ)) X ∈ fve_W_G3 U Hs}

/-! ## Measurability / stopping-time structure -/

lemma fve_W_G1_dep (n1 K U h1 c1 : ℕ) :
    DepOn (Finset.Icc (-(n1 : ℤ)) (-1)) (tildeE n1 K U h1 c1) :=
  fve_W_rec_depN h1 n1 (fun j l c => n1 - K ≤ j ∧ j ≤ n1 ∧ (c1 : ℤ) - U ≤ l ∧ l ≤ c1 ∧ c ≤ c1)
    (fun _ _ _ h => h.2.1)

lemma fve_W_G2_dep (U : ℕ) :
    DepOn (Finset.Icc (-((U ^ 2 + 2 * U ^ 2 + 1 : ℕ) : ℤ)) (-1)) (fve_W_G2 U) :=
  fve_W_rec_depN U _ _ fve_W_boxP_le

lemma fve_W_G3_dep (U Hs : ℕ) :
    DepOn (Finset.Icc (-((U ^ 2 + 2 * U ^ 2 + 1 : ℕ) : ℤ)) (-1)) (fve_W_G3 U Hs) :=
  fve_W_swap_dep (fve_W_rec_depN U _ _ fve_W_boxP_le)

lemma fve_W_A1_dep (x : List Sym) (n1 K U h1 c1 t : ℕ) :
    DepOn (Finset.Icc (-(t : ℤ)) (-1))
      (fve_W_A1 x n1 K U h1 c1 ∩ {X | fve_W_t1 x.length h1 X = t}) :=
  fve_W_comp (A := fve_S x) (τ := fun _ => x.length) (σ := fun Y => JH Y h1)
    (fve_W_dep_S x) (fve_W_rec_dep h1
      (fun j l c => n1 - K ≤ j ∧ j ≤ n1 ∧ (c1 : ℤ) - U ≤ l ∧ l ≤ c1 ∧ c ≤ c1)) t

lemma fve_W_A2_dep (x : List Sym) (n1 K U h1 c1 t : ℕ) :
    DepOn (Finset.Icc (-(t : ℤ)) (-1))
      (fve_W_A2 x n1 K U h1 c1 ∩ {X | fve_W_t2 x.length h1 U X = t}) :=
  fve_W_comp (fve_W_A1_dep x n1 K U h1 c1) (fve_W_rec_dep U _) t

lemma fve_W_A3_dep (x : List Sym) (n1 K U h1 c1 Hs t : ℕ) :
    DepOn (Finset.Icc (-(t : ℤ)) (-1))
      (fve_W_A3 x n1 K U h1 c1 Hs ∩ {X | fve_W_t3 x.length h1 U X = t}) :=
  fve_W_comp (fve_W_A2_dep x n1 K U h1 c1) (fve_W_srec_dep U _) t

/-- **Product lower bound for the three preparatory stages.** -/
theorem fve_W_A3_mu (p : unitInterval) (x : List Sym) (n1 K U h1 c1 Hs : ℕ) :
    mu p (fve_W_G3 U Hs) * (mu p (fve_W_G2 U) * (mu p (tildeE n1 K U h1 c1) * mu p (fve_S x))) ≤
      mu p (fve_W_A3 x n1 K U h1 c1 Hs) := by
  obtain ⟨m1, d1⟩ := fve_W_negDep_of_depOn (fve_W_G1_dep n1 K U h1 c1)
  obtain ⟨m2, d2⟩ := fve_W_negDep_of_depOn (fve_W_G2_dep U)
  obtain ⟨m3, d3⟩ := fve_W_negDep_of_depOn (fve_W_G3_dep U Hs)
  have s1 := fve_W_sm p (A := fve_S x) (τ := fun _ => x.length) (fve_W_dep_S x)
    (fun _ => tildeE n1 K U h1 c1) (fun _ => m1) (fun _ => d1) _ (fun _ _ => le_rfl)
  have s2 := fve_W_sm p (fve_W_A1_dep x n1 K U h1 c1) (fun _ => fve_W_G2 U) (fun _ => m2)
    (fun _ => d2) _ (fun _ _ => le_rfl)
  have s3 := fve_W_sm p (fve_W_A2_dep x n1 K U h1 c1) (fun _ => fve_W_G3 U Hs) (fun _ => m3)
    (fun _ => d3) _ (fun _ _ => le_rfl)
  calc _ ≤ mu p (fve_W_G3 U Hs) * (mu p (fve_W_G2 U) * mu p (fve_W_A1 x n1 K U h1 c1)) := by
        gcongr; exact s1
    _ ≤ mu p (fve_W_G3 U Hs) * mu p (fve_W_A2 x n1 K U h1 c1) := by gcongr; exact s2
    _ ≤ _ := s3

/-! ## Deterministic analysis of the three stages -/

lemma fve_W_window_S {X : Seq} {x : List Sym} (hX : X ∈ fve_S x) :
    window X (-(x.length : ℤ)) (-1) = reduce x := by
  unfold window; rw [hX]

lemma fve_W_hf_le (O : List Demand) : fvd_hf O ≤ O.count (.ord .H) := by
  unfold fvd_hf fvd_pre; exact (List.takeWhile_prefix _).sublist.count_le _

lemma fve_W_cf_le (O : List Demand) : fvd_cf O ≤ O.count (.ord .C) := by
  unfold fvd_cf fvd_pre; exact (List.takeWhile_prefix _).sublist.count_le _

/-- **The word `z` after the three preparatory stages.** -/
theorem fve_W_A3_det {x : List Sym} {n1 K U h1 c1 Hs l : ℕ} {X : Seq}
    (hX : X ∈ fve_W_A3 x n1 K U h1 c1 Hs) (hxB : (reduce x).burgers = []) (hU : 1 ≤ U)
    (hf : fve_f x ≤ U) (hh : 2 * U + 1 ≤ fve_h x) (hh1 : h1 = fve_h x - 2 * U) (hl8 : 8 * U ≤ l)
    (hlc : l ≤ fve_c x) (hc1 : c1 = fve_c x - l + 7 * U) :
    (window X (-(fve_W_t3 x.length h1 U X : ℤ)) (-1)).burgers = [] ∧
      Hs + U ≤ fvd_hf (window X (-(fve_W_t3 x.length h1 U X : ℤ)) (-1)).orders ∧
      2 * U ≤ fvd_cf (window X (-(fve_W_t3 x.length h1 U X : ℤ)) (-1)).orders ∧
      (window X (-(fve_W_t3 x.length h1 U X : ℤ)) (-1)).orders.count (.ord .H) ≤ Hs + 6 * U ∧
      (window X (-(fve_W_t3 x.length h1 U X : ℤ)) (-1)).orders.count .flex ≤ U ∧
      l ≤ (window X (-(fve_W_t3 x.length h1 U X : ℤ)) (-1)).orders.count (.ord .C) + 5 * U ∧
      (window X (-(fve_W_t3 x.length h1 U X : ℤ)) (-1)).orders.count (.ord .C) ≤ l ∧
      x.length + (n1 - K) + 2 * U ^ 2 ≤ fve_W_t3 x.length h1 U X ∧
      fve_W_t3 x.length h1 U X ≤ x.length + n1 + 2 * (3 * U ^ 2 + 1) := by
  obtain ⟨⟨⟨hS, hG1⟩, hG2⟩, hG3⟩ := hX
  have ht1 : fve_W_t1 x.length h1 X = x.length + JH (shiftBy (-(x.length : ℤ)) X) h1 := rfl
  have ht2 : fve_W_t2 x.length h1 U X = fve_W_t1 x.length h1 X +
      JH (shiftBy (-(fve_W_t1 x.length h1 X : ℤ)) X) U := rfl
  have ht3 : fve_W_t3 x.length h1 U X = fve_W_t2 x.length h1 U X +
      JH (swapSeq (shiftBy (-(fve_W_t2 x.length h1 U X : ℤ)) X)) U := rfl
  have hw0 := fve_W_window_S hS
  -- stage 1
  obtain ⟨g1a, g1b, g1c, g1d, g1e, g1f⟩ := hG1
  have hP0 : (window X (-(x.length : ℤ)) (-1)).burgers = [] := by rw [hw0]; exact hxB
  have e0H : (window X (-(x.length : ℤ)) (-1)).orders.count (.ord .H) = fve_h x := by
    rw [hw0]; rfl
  have e0C : (window X (-(x.length : ℤ)) (-1)).orders.count (.ord .C) = fve_c x := by
    rw [hw0]; rfl
  have e0F : (window X (-(x.length : ℤ)) (-1)).orders.count .flex = fve_f x := by
    rw [hw0]; rfl
  have st1 := fve_W_stageH (X := X) (t := x.length) (m := h1) (by omega) hP0 g1a
    (by rw [e0H]; omega) (by rw [e0C]; omega)
  try simp only at st1
  rw [e0H, e0C, e0F, ← ht1] at st1
  obtain ⟨b1, h1a, h1b, c1a, c1b, f1, -, -⟩ := st1
  -- stage 2
  obtain ⟨g2a, g2b, g2c, g2d, g2e, g2f⟩ := hG2
  have g2f' : NC (shiftBy (-(fve_W_t1 x.length h1 X : ℤ)) X)
      (JH (shiftBy (-(fve_W_t1 x.length h1 X : ℤ)) X) U) ≤ U := by
    have := g2f; simp only [one_mul] at this; exact_mod_cast this
  have st2 := fve_W_stageH (X := X) (t := fve_W_t1 x.length h1 X) (m := U) hU b1
    g2a (by omega) (by omega)
  try simp only at st2
  rw [← ht2] at st2
  obtain ⟨b2, h2a, h2b, c2a, c2b, f2, cf2, -⟩ := st2
  -- stage 3
  obtain ⟨g3a, g3b, g3c, g3d, g3e, g3f⟩ := hG3
  have g3f' : NC (swapSeq (shiftBy (-(fve_W_t2 x.length h1 U X : ℤ)) X))
      (JH (swapSeq (shiftBy (-(fve_W_t2 x.length h1 U X : ℤ)) X)) U) ≤ U := by
    have := g3f; simp only [one_mul] at this; exact_mod_cast this
  have st3 := fve_W_stageC (X := X) (t := fve_W_t2 x.length h1 U X) (m := U) hU b2
    g3a (by omega) (by omega)
  try simp only at st3
  rw [← ht3] at st3
  obtain ⟨b3, c3a, c3b, h3a, h3b, f3, hf3, cf3⟩ := st3
  have hle := fve_W_hf_le (window X (-(fve_W_t3 x.length h1 U X : ℤ)) (-1)).orders
  try simp only [fve_W_P2, fve_W_P3, fve_W_boxP] at g2b g2c g2d g2e g3b g3c g3d g3e
  try push_cast at g2d g2e g3d g3e
  refine ⟨b3, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end FV
