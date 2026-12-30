import OMAReductions.R_finance_berry_two_armed_bandit_R3

/-!
Shared definitions and elementary inequalities for the two proofs.
There is no interval certificate in this module.
-/

/- Core -/

namespace BerryUniform
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange monotone_gap swap_gap avg_le equal_actions swap_value)
noncomputable section

/- A single failure in Berry's finite-horizon Bernoulli bandit.
   The exchange identity and coordinate comparison are imported from
   OMA reduction R3 by @JasonZhu314, following @TommyMaHaoKun. -/

structure Arm where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

def s (A : Arm) : ℝ := A.a + A.b
def p (A : Arm) : ℝ := A.a / s A
def W (A : Arm) : Arm := ⟨A.a + 1, A.b, add_pos A.ha one_pos, A.hb⟩
def D (A : Arm) : Arm := ⟨A.a, A.b + 1, A.ha, add_pos A.hb one_pos⟩

lemma s_pos (A : Arm) : 0 < s A := add_pos A.ha A.hb
lemma p_pos (A : Arm) : 0 < p A := div_pos A.ha (s_pos A)
lemma p_lt (A : Arm) : p A < 1 := (div_lt_one (s_pos A)).mpr (lt_add_of_pos_right _ A.hb)
lemma p_nonneg (A : Arm) : 0 ≤ p A := (p_pos A).le
lemma q_pos (A : Arm) : 0 < 1-p A := sub_pos.mpr (p_lt A)
lemma q_nonneg (A : Arm) : 0 ≤ 1-p A := (q_pos A).le
lemma sW (A : Arm) : s (W A) = s A + 1 := by unfold s W; dsimp; ring
lemma sD (A : Arm) : s (D A) = s A + 1 := by unfold s D; dsimp; ring
lemma pW (A : Arm) : p (W A) = (A.a+1)/(s A+1) := by unfold p; rw [sW]; rfl
lemma pD (A : Arm) : p (D A) = A.a/(s A+1) := by unfold p; rw [sD]; rfl
lemma ps (A : Arm) : p A * s A = A.a := div_mul_cancel₀ _ (s_pos A).ne'
lemma qeq (A : Arm) : A.b / (A.a + A.b) = 1 - p A := by
  have ha := A.ha
  have hb := A.hb
  unfold p s
  field_simp
  ring

lemma pD_lt (A : Arm) : p (D A) < p A := by
  rw [pD]
  exact div_lt_div_of_pos_left A.ha (s_pos A) (lt_add_of_pos_right _ one_pos)

lemma p_ltW (A : Arm) : p A < p (W A) := by
  rw [pW]
  have hs := s_pos A
  unfold p
  rw [div_lt_div_iff₀ hs (by positivity)]
  have h : A.a < s A := lt_add_of_pos_right _ A.hb
  linarith only [h]

lemma p_avg (A : Arm) : p A*p (W A)+(1-p A)*p (D A) = p A := by
  rw [pW,pD]
  have hs := s_pos A
  unfold p
  field_simp
  ring

def G (n : ℕ) (A B : Arm) : ℝ :=
  pullFirst n A.a A.b B.a B.b - pullSecond n A.a A.b B.a B.b

def J (n : ℕ) (A B : Arm) : ℝ := max (G n A B) 0
def F (n : ℕ) (A B : Arm) : ℝ := max (-G n A B) 0

def posAvg (n : ℕ) (A B : Arm) : ℝ :=
  p A * J n (W A) B + (1-p A) * J n (D A) B
def negAvg (n : ℕ) (A B : Arm) : ℝ :=
  p B * F n A (W B) + (1-p B) * F n A (D B)

lemma G_zero (A B : Arm) : G 0 A B = p A - p B := by
  simp [G, pullFirst, pullSecond, value, p, s]

lemma G_succ (n : ℕ) (A B : Arm) :
    G (n+1) A B = posAvg n A B - negAvg n A B := by
  unfold G
  rw [exchange n _ _ _ _ (s_pos A) (s_pos B)]
  dsimp only
  rw [qeq A,qeq B]
  rfl

lemma G_swap (n : ℕ) (A B : Arm) : G n A B = -G n B A :=
  swap_gap n A.a A.b B.a B.b

lemma F_swap (n : ℕ) (A B : Arm) : F n A B = J n B A := by
  unfold F J
  rw [G_swap,neg_neg]

lemma G_mono (n : ℕ) {A C : Arm} (B : Arm) (ha : A.a ≤ C.a) (hb : C.b ≤ A.b) :
    G n A B ≤ G n C B :=
  monotone_gap n A.a A.b C.a C.b B.a B.b A.ha C.hb B.ha B.hb ha hb

lemma G_anti (n : ℕ) (A : Arm) {B C : Arm} (ha : B.a ≤ C.a) (hb : C.b ≤ B.b) :
    G n A C ≤ G n A B := by
  rw [G_swap n A C, G_swap n A B]
  exact neg_le_neg (G_mono n A ha hb)

lemma G_order (n : ℕ) (A B : Arm) : G n (D A) B ≤ G n (W A) B :=
  G_mono n B (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)

lemma G_fail (n : ℕ) (A B : Arm) : G n (D A) B ≤ G n A (D B) :=
  le_trans (G_mono n B (show (D A).a ≤ A.a from le_rfl) (le_add_of_nonneg_right zero_le_one))
    (G_anti n A le_rfl (le_add_of_nonneg_right zero_le_one))

lemma G_bad (n : ℕ) {A B : Arm} (ha : A.a ≤ B.a) (hb : B.b ≤ A.b) : G n A B ≤ 0 := by
  calc G n A B ≤ G n B B := G_mono n B ha hb
       _ = 0 := sub_eq_zero.mpr (equal_actions n B.a B.b)

lemma J_nonneg (n : ℕ) (A B : Arm) : 0 ≤ J n A B := le_max_right _ _
lemma F_nonneg (n : ℕ) (A B : Arm) : 0 ≤ F n A B := le_max_right _ _
lemma J_order (n : ℕ) (A B : Arm) : J n (D A) B ≤ J n (W A) B :=
  max_le_max_right _ (G_order n A B)
lemma F_order (n : ℕ) (A B : Arm) : F n (W A) B ≤ F n (D A) B :=
  max_le_max_right _ (neg_le_neg (G_order n A B))
lemma J_eq (n : ℕ) {A B : Arm} (h : 0 ≤ G n A B) : J n A B = G n A B :=
  max_eq_left h
lemma F_eq (n : ℕ) {A B : Arm} (h : 0 ≤ G n A B) : F n A B = 0 :=
  max_eq_right (neg_nonpos.mpr h)

lemma F_J (n : ℕ) (A B : Arm) : F n A B = J n A B - G n A B := by
  unfold F J
  rcases le_total (G n A B) 0 with h|h
  · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h,zero_sub]
  · rw [max_eq_right (neg_nonpos.mpr h), max_eq_left h,sub_self]

lemma F_succ (n : ℕ) (A B : Arm) :
    F (n+1) A B = negAvg n A B - posAvg n A B + J (n+1) A B := by
  rw [F_J,G_succ]
  ring

lemma F_cost (n : ℕ) (A B : Arm) : p B * F n A (W B) ≤ negAvg n A B :=
  le_add_of_nonneg_right (mul_nonneg (q_nonneg B) (F_nonneg n _ _))
end
end BerryUniform

namespace BerryUniform
noncomputable section

lemma p_coord {A C : Arm} (ha : A.a ≤ C.a) (hb : C.b ≤ A.b) : p A ≤ p C := by
  unfold p
  apply (div_le_div_iff₀ (s_pos A) (s_pos C)).mpr
  unfold s
  nlinarith only [mul_le_mul_of_nonneg_left hb A.ha.le,
    mul_le_mul_of_nonneg_right ha A.hb.le]

def gain (m : ℕ) (A B : Arm) : Prop :=
  (1-p A) * J m (D A) B ≤ J (m+1) A B

lemma gain_weak {m : ℕ} {A B : Arm} (h : G m (D A) B ≤ 0) : gain m A B := by
  unfold gain
  rw [show J m (D A) B = 0 from max_eq_right h,mul_zero]
  exact J_nonneg _ _ _

lemma gain_cost {m : ℕ} {A B : Arm} (h : gain m A B) (hg : 0 < G m (D A) B) :
    negAvg m A B ≤ p A * J m (W A) B := by
  unfold gain at h
  have hp : 0 < J m (D A) B := hg.trans_le (le_max_left _ _)
  have hJ := lt_of_lt_of_le (mul_pos (q_pos A) hp) h
  have hG : 0 < G (m+1) A B := by
    by_contra! hG
    exact hJ.not_ge (max_le hG le_rfl)
  rw [J_eq (m+1) hG.le,G_succ] at h
  unfold posAvg at h
  linarith only [h]

lemma lower_arm {A B : Arm} (h : p B ≤ p A) :
    ∃ C : Arm, s C = s A ∧ p C = p B ∧ C.a ≤ A.a ∧ A.b ≤ C.b := by
  let C : Arm := ⟨p B*s A,(1-p B)*s A,
    mul_pos (p_pos B) (s_pos A),mul_pos (q_pos B) (s_pos A)⟩
  have hs : s C = s A := by
    change p B*s A+(1-p B)*s A = s A
    ring
  have he : p C = p B := by
    unfold p at ⊢
    rw [hs]
    exact mul_div_cancel_right₀ (p B) (s_pos A).ne'
  have ha : C.a ≤ A.a := (mul_le_mul_of_nonneg_right h (s_pos A).le).trans_eq (ps A)
  refine ⟨C,hs,he,ha,?_⟩
  unfold s at hs
  linarith only [hs,ha]

/-- Probability of the all-success record, including the empty record. -/
def wins : ℕ → Arm → ℝ
  | 0, _ => 1
  | k+1, X => p X * wins k (W X)

/-- Posterior mean on the same record. -/
def top (k : ℕ) (X : Arm) : ℝ := (X.a + k) / (s X + k)

lemma wins_pos (k : ℕ) (X : Arm) : 0 < wins k X := by
  induction k generalizing X with
  | zero => exact one_pos
  | succ k ih => exact mul_pos (p_pos X) (ih (W X))

lemma top_next (k : ℕ) (X : Arm) : top (k+1) X = top k (W X) := by
  rw [top, top, sW, Nat.cast_succ]
  change (X.a + ((k:ℝ)+1)) / _ = (X.a+1+k) / _
  rw [show X.a + ((k:ℝ)+1) = X.a+1+k by ring, show s X + ((k:ℝ)+1) = s X+1+k by ring]

def bonus (k : ℕ) (X Y : Arm) : ℝ := wins k X * (top k X - top k Y)

lemma bonus_zero (X Y : Arm) : bonus 0 X Y = p X - p Y := by
  simp [bonus, wins, top, p]

lemma bonus_next (k : ℕ) (X Y : Arm) :
    bonus (k+1) X Y = p X * bonus k (W X) (W Y) := by
  rw [bonus, wins, top_next, top_next, bonus, mul_assoc]

lemma weighted_step {r q x u y v z : ℝ} (h : r ≤ q) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hx : x+z ≤ u) (hy : y ≤ v) (ho : y ≤ x) :
    r*x + (1-r)*y + q*z ≤ q*u + (1-q)*v := by
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ho),
    mul_le_mul_of_nonneg_left hx hq, mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hq')]

lemma top_diff (n : ℕ) (X Y : Arm) :
    top n X - top n Y =
      ((p X-p Y)*s X*(s Y+n) + n*(1-p Y)*(s Y-s X)) /
        ((s X+n)*(s Y+n)) := by
  have hx := s_pos X
  have hy := s_pos Y
  unfold top
  rw [← ps X, ← ps Y]
  field_simp
  ring

lemma bonus_strict (n : ℕ) (X Y : Arm) (ho : s X ≤ s Y) (he : p Y ≤ p X)
    (h : p Y < p X ∨ (0 < n ∧ s X < s Y)) : 0 < bonus n X Y := by
  have hx := s_pos X
  have hy := s_pos Y
  have hq := q_pos Y
  have hm := sub_nonneg.mpr he
  have hd := sub_nonneg.mpr ho
  rw [bonus, top_diff]
  apply mul_pos (wins_pos n X)
  apply div_pos _ (by positivity)
  rcases h with hp|⟨hn,hs⟩
  · have := sub_pos.mpr hp
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  · have := sub_pos.mpr hs
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

end
end BerryUniform
