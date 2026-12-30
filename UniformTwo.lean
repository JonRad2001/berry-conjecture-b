import OMAReductions.R_finance_berry_two_armed_bandit_R3

/-!
# Berry's finite Bernoulli bandit through two expected further successes

For all positive real beta shapes, ordered masses and ordered means,
the smaller-mass arm with larger mean is optimal initially whenever
the number of remaining pulls times the other mean is at most two.

The final theorem is BerryUniform.uniform_two.
The four-dimensional numerical bound is verified with exact arithmetic
in the kernel. No external decision procedure is required.

This file extends the one-success proof prepared for Jonathan Radeck
with OpenAI Codex. The common recursion and short-horizon result are
from the OMA R3 reduction by @JasonZhu314 after @TommyMaHaoKun.
The earlier arguments of @Magicalliuning and PythonProgrammer77
motivated the one-failure estimate.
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
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange monotone_gap swap_gap avg_le equal_actions swap_value)
noncomputable section

/- Bellman information estimates. The floor argument follows Liuning Peng's
   linear concentration criterion. Here the floor drops by a fixed amount
   using just two inequalities local to each arm. -/
def V (n : ℕ) (A B : Arm) : ℝ := value n A.a A.b B.a B.b
def E (A : Arm) (x y : ℝ) : ℝ := p A*x + (1-p A)*y
def leftV (n : ℕ) (A B : Arm) : ℝ := p A + E A (V n (W A) B) (V n (D A) B)
def rightV (n : ℕ) (A B : Arm) : ℝ := p B + E B (V n A (W B)) (V n A (D B))

lemma E_le (A : Arm) {x y u v : ℝ} (h : x ≤ u) (k : y ≤ v) : E A x y ≤ E A u v :=
  add_le_add (mul_le_mul_of_nonneg_left h (p_nonneg A))
    (mul_le_mul_of_nonneg_left k (q_nonneg A))

lemma E_const (A : Arm) (x : ℝ) : E A x x = x := by unfold E; ring
lemma E_mean (A : Arm) : E A (p (W A)) (p (D A)) = p A := p_avg A

lemma leftV_eq (n : ℕ) (A B : Arm) :
    pullFirst n A.a A.b B.a B.b = leftV n A B := by
  unfold pullFirst leftV E V
  rw [qeq A]
  change p A * (1 + V n (W A) B) + (1-p A)*V n (D A) B =
    p A + (p A*V n (W A) B + (1-p A)*V n (D A) B)
  ring

lemma rightV_eq (n : ℕ) (A B : Arm) :
    pullSecond n A.a A.b B.a B.b = rightV n A B := by
  unfold pullSecond rightV E V
  rw [qeq B]
  change p B * (1 + V n A (W B)) + (1-p B)*V n A (D B) =
    p B + (p B*V n A (W B) + (1-p B)*V n A (D B))
  ring

lemma V_step (n : ℕ) (A B : Arm) :
    V (n+1) A B = max (leftV n A B) (rightV n A B) := by
  rw [← leftV_eq, ← rightV_eq]
  rfl

lemma G_value (n : ℕ) (A B : Arm) : G n A B = leftV n A B - rightV n A B := by
  unfold G
  rw [leftV_eq,rightV_eq]

lemma V_left (n : ℕ) (A B : Arm) : leftV n A B ≤ V (n+1) A B :=
  (le_max_left _ _).trans_eq (V_step n A B).symm
lemma V_right (n : ℕ) (A B : Arm) : rightV n A B ≤ V (n+1) A B :=
  (le_max_right _ _).trans_eq (V_step n A B).symm

lemma p_coord {A C : Arm} (ha : A.a ≤ C.a) (hb : C.b ≤ A.b) : p A ≤ p C := by
  unfold p
  apply (div_le_div_iff₀ (s_pos A) (s_pos C)).mpr
  unfold s
  nlinarith only [mul_le_mul_of_nonneg_left hb A.ha.le,
    mul_le_mul_of_nonneg_right ha A.hb.le]

lemma V_mono (n : ℕ) {A C : Arm} (B : Arm) (ha : A.a ≤ C.a) (hb : C.b ≤ A.b) :
    V n A B ≤ V n C B := by
  induction n generalizing A B C with
  | zero => exact le_rfl
  | succ n ih =>
    rw [V_step,V_step]
    apply max_le_max
    · have hp := p_coord ha hb
      refine add_le_add hp (avg_le (p_nonneg A) (p_lt A).le hp ?_ ?_ ?_)
      · exact ih B (add_le_add_left ha 1) hb
      · exact ih B ha (add_le_add_left hb 1)
      · exact ih B (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
    · exact add_le_add le_rfl (E_le B (ih (W B) ha hb) (ih (D B) ha hb))

lemma V_floor (n : ℕ) (A B : Arm) : (n : ℝ)*p B ≤ V n A B := by
  induction n generalizing B with
  | zero => simp [V,value]
  | succ n ih =>
    rw [Nat.cast_succ]
    refine le_trans ?_ (V_right n A B)
    refine le_trans ?_ (add_le_add le_rfl (E_le B (ih (W B)) (ih (D B))))
    unfold E
    linear_combination -(n:ℝ) * p_avg B

lemma V_free (n : ℕ) (A B : Arm) : V n A B ≤ E B (V n A (W B)) (V n A (D B)) := by
  induction n generalizing A B with
  | zero =>
    change (0 : ℝ) ≤ E B 0 0
    rw [E_const]
  | succ n ih =>
    rw [V_step]
    apply max_le
    · refine le_trans (add_le_add le_rfl (E_le A (ih (W A) B) (ih (D A) B))) ?_
      refine le_trans ?_ (E_le B (V_left n A (W B)) (V_left n A (D B)))
      unfold leftV E
      exact le_of_eq (by ring)
    · refine le_trans (add_le_add le_rfl (E_le B (ih A (W B)) (ih A (D B)))) ?_
      refine le_trans ?_ (E_le B (V_right n A (W B)) (V_right n A (D B)))
      unfold rightV E
      linear_combination -p_avg B

lemma free_info (n : ℕ) (A B : Arm) :
    G n A B ≤ p A-p B+p A*(V n (W A) B - (n:ℝ)*p B) := by
  have hd : V n (D A) B ≤ V n A B :=
    V_mono n B le_rfl (le_add_of_nonneg_right zero_le_one)
  have hfree := V_free n A B
  have hp := p_nonneg A
  have hq := q_nonneg A
  rw [G_value]
  unfold leftV rightV
  unfold E at hfree ⊢
  linear_combination hfree + (1-p A) * hd + p A * V_floor n A B
end
end BerryUniform

namespace BerryUniform
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (exchange monotone_gap swap_gap avg_le equal_actions swap_value)
noncomputable section


noncomputable def tail : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, c, d, L => max (c / (c + d) - L) 0
  | k + 1, c, d, L =>
    c / (c + d) * tail k (c + 1) d L + (1 - c / (c + d)) * tail k c (d + 1) L

lemma mix_sq (M B C p q r : ℝ) (hp : p * q + (1 - p) * r = p) :
    p * ((M * q + B) ^ 2 + M ^ 2 * q * C) +
      (1-p) * ((M * r + B) ^ 2 + M ^ 2 * r * C) =
      (M * p + B) ^ 2 + M ^ 2 * p * (C + (1-p) * (q-r)^2) := by
  calc
    _ = (M * (p*q+(1-p)*r) + B)^2 +
        M ^ 2 * ((p*q+(1-p)*r) * C + p*(1-p)*(q-r)^2) := by ring
    _ = _ := by rw [hp]; ring

lemma variance_share {T k p : ℝ} (hT : 0 < T) (hk : 0 ≤ k) (hp : 0 ≤ p) :
    k / ((T+1)*(T+1+k)) + (1-p) * (1/(T+1))^2 ≤
      (k+1)/(T*(T+(k+1))) := by
  calc
    _ ≤ k / ((T+1)*(T+1+k)) + 1/(T*(T+1)) := by
      apply add_le_add le_rfl
      calc
        _ ≤ 1 * (1/(T+1))^2 := by gcongr; exact sub_le_self _ hp
        _ ≤ _ := by
          rw [one_mul, div_pow, one_pow, pow_two]
          gcongr
          linarith
    _ = _ := by
      have h : 0 < T+1+k := by positivity
      rw [show T+(k+1) = T+1+k by ring]
      field_simp
      ring

lemma tail_quad (k : ℕ) {c d L M B R : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : ∀ t : ℝ, R * max (t-L) 0 ≤ (M*t+B)^2) :
    R * tail k c d L ≤ (M*(c/(c+d))+B)^2 +
      M^2 * (c/(c+d)) * ((k:ℝ)/((c+d)*(c+d+k))) := by
  induction k generalizing c d with
  | zero => simpa [tail] using h (c / (c+d))
  | succ k ih =>
    let T := c+d
    let p := c/T
    let q := (c+1)/(T+1)
    let r := c/(T+1)
    let C := (k:ℝ)/((T+1)*(T+1+k))
    have ht : 0 < T := by unfold T; positivity
    have hp : 0 ≤ p := by unfold p; positivity
    have hpp : 0 ≤ 1-p := sub_nonneg.mpr ((div_le_one ht).mpr (by unfold T; linarith))
    have hmean : p*q + (1-p)*r = p := by
      unfold p q r
      field_simp
      ring
    have hdiff : q-r = 1/(T+1) := by unfold q r; rw [← sub_div]; ring
    have hq : R * tail k (c+1) d L ≤ (M*q+B)^2 + M^2*q*C := by
      simpa only [q, C, T, show c+1+d = c+d+1 by ring] using
        ih (c := c+1) (d := d) (by positivity) hd
    have hr : R * tail k c (d+1) L ≤ (M*r+B)^2 + M^2*r*C := by
      simpa only [r, C, T, ← add_assoc] using ih (c := c) (d := d+1) hc (by positivity)
    rw [tail, Nat.cast_succ]
    calc
      _ = p * (R * tail k (c+1) d L) + (1-p) * (R * tail k c (d+1) L) := by
        unfold p T; ring
      _ ≤ p * ((M*q+B)^2 + M^2*q*C) + (1-p) * ((M*r+B)^2 + M^2*r*C) :=
        add_le_add (mul_le_mul_of_nonneg_left hq hp) (mul_le_mul_of_nonneg_left hr hpp)
      _ = (M*p+B)^2 + M^2*p*(C + (1-p)*(q-r)^2) := mix_sq M B C p q r hmean
      _ ≤ _ := by
        rw [hdiff]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (variance_share ht (Nat.cast_nonneg k) hp) (mul_nonneg (sq_nonneg _) hp))

def L (A : Arm) : ℝ := (A.a+2)/(s A+1)
def cost (m : ℕ) (A B : Arm) : ℝ := tail m B.a B.b (L A)

lemma cost_zero (A B : Arm) : cost 0 A B = max (p B - L A) 0 := by
  unfold cost
  rw [tail]
  rfl

lemma cost_succ (m : ℕ) (A B : Arm) :
    cost (m+1) A B = p B * cost m A (W B) + (1-p B) * cost m A (D B) := by
  unfold cost
  rw [tail]
  rfl

lemma cost_nonneg (m : ℕ) (A B : Arm) : 0 ≤ cost m A B := by
  induction m generalizing B with
  | zero => rw [cost_zero]; exact le_max_right _ _
  | succ m ih =>
    rw [cost_succ]
    exact add_nonneg (mul_nonneg (p_nonneg B) (ih _)) (mul_nonneg (q_nonneg B) (ih _))

def wt (A : Arm) : ℝ := if A.a ≤ 1 then p A else 0

def K (m : ℕ) (A B : Arm) : ℝ :=
  F (m+1) A B - (1+wt A)*F m (D A) B + p A * F m (W A) B

def T (m : ℕ) (A B : Arm) : ℝ :=
  negAvg m A B - p A * J m (W A) B - (1+wt A)*F m (D A) B + p A * F m (W A) B

def cap (m : ℕ) (A B : Arm) : ℝ :=
  if A.a ≤ 1 then 0 else p A * cost m A B

def Kavg (m : ℕ) (A B : Arm) : ℝ :=
  p B * K m A (W B) + (1-p B) * K m A (D B)

def gain (m : ℕ) (A B : Arm) : Prop :=
  (1-p A) * J m (D A) B ≤ J (m+1) A B

lemma wt_pos (A : Arm) : 0 ≤ wt A := by
  unfold wt
  split
  · exact p_nonneg A
  · exact le_rfl

lemma cap_pos (m : ℕ) (A B : Arm) : 0 ≤ cap m A B := by
  unfold cap
  split
  · exact le_rfl
  · exact mul_nonneg (p_nonneg A) (cost_nonneg m A B)

lemma K_off (m : ℕ) {A B : Arm} (h : 0 ≤ G (m+1) A B) : K m A B ≤ 0 := by
  unfold K
  rw [F_eq (m+1) h]
  have h₁ := mul_le_mul_of_nonneg_left (F_order m A B) (p_nonneg A)
  have h₂ := mul_nonneg (q_nonneg A) (F_nonneg m (D A) B)
  have h₃ := mul_nonneg (wt_pos A) (F_nonneg m (D A) B)
  linarith only [h₁,h₂,h₃]

lemma K_cap {m : ℕ} {A B : Arm} (h : T m A B ≤ cap m A B) : K m A B ≤ cap m A B := by
  rcases le_or_gt 0 (G (m+1) A B) with hg|hg
  · exact (K_off m hg).trans (cap_pos m A B)
  have hf : F (m+1) A B = -G (m+1) A B := max_eq_left (neg_nonneg.mpr hg.le)
  unfold K
  rw [hf,G_succ]
  unfold posAvg
  unfold T at h
  linarith only [h,mul_nonneg (q_nonneg A) (J_nonneg m (D A) B)]

lemma gain_weak {m : ℕ} {A B : Arm} (h : G m (D A) B ≤ 0) : gain m A B := by
  unfold gain
  rw [show J m (D A) B = 0 from max_eq_right h,mul_zero]
  exact J_nonneg _ _ _

lemma gain_T {m : ℕ} {A B : Arm} (hg : 0 < G m (D A) B) (ht : T m A B ≤ 0) :
    gain m A B := by
  unfold T at ht
  rw [F_eq m hg.le] at ht
  refine le_trans ?_ (show G (m+1) A B ≤ J (m+1) A B from le_max_left _ _)
  rw [G_succ]
  unfold posAvg
  linarith only [ht,mul_nonneg (p_nonneg A) (F_nonneg m (W A) B)]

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

lemma T_zero_id (A : Arm) : p (D A) - p A - p A*p (W A) = -p A*L A := by
  rw [pD,pW]
  have hs := s_pos A
  unfold p L
  field_simp
  ring

lemma T_step (m : ℕ) (A B : Arm) :
    T (m+1) A B =
    Kavg m A B - (1+wt A)*(J (m+1) (D A) B - (1-p (D A))*J m (D (D A)) B)
    + ((1+wt A)*p (D A)-p A*(1-p (W A)))*J m (W (D A)) B
    - p A * p (W A)*J m (W (W A)) B := by
  unfold T Kavg K
  rw [F_succ m (D A) B,F_succ m (W A) B]
  unfold posAvg negAvg
  rw [show D (W A) = W (D A) by rfl]
  ring

lemma mixed_nonneg (A : Arm) :
    0 ≤ (1+wt A)*p (D A)-p A*(1-p (W A)) := by
  have he : p (D A)-p A*(1-p (W A)) = p A*p (D A) := by
    linarith only [p_avg A]
  linarith only [he,mul_nonneg (wt_pos A) (p_nonneg (D A)),mul_nonneg (p_nonneg A) (p_nonneg (D A))]

lemma T_le {m : ℕ} {A B : Arm} (h : gain m (D A) B) :
    T (m+1) A B ≤ Kavg m A B + ((1+wt A)*p (D A)-p A)*J m (W (W A)) B := by
  rw [T_step]
  unfold gain at h
  have hc := mul_nonneg (add_nonneg zero_le_one (wt_pos A)) (sub_nonneg.mpr h)
  have he : J m (W (D A)) B ≤ J m (W (W A)) B := J_order m (W A) B
  have hd := mul_le_mul_of_nonneg_left he (mixed_nonneg A)
  linarith only [hc,hd]

lemma coeff (A : Arm) :
    (1+wt A)*p (D A)-p A ≤ 0 := by
  have hs := s_pos A
  unfold wt
  split
  next h =>
    rw [pD]
    have hp := p_pos A
    have he : (1+p A)*(A.a/(s A+1))-p A = p A*(A.a-1)/(s A+1) := by
      unfold p
      field_simp
      ring
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h)) (by positivity)
  next =>
    rw [add_zero,one_mul]
    exact sub_nonpos.mpr (pD_lt A).le

lemma gain_cost_pos {m : ℕ} {A B : Arm} (h : gain m A B) (hg : 0 < G (m+1) A B) :
    negAvg m A B ≤ p A * J m (W A) B := by
  unfold gain at h
  rw [J_eq (m+1) hg.le,G_succ] at h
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

end
end BerryUniform

/- Moment -/

namespace BerryUniform
noncomputable section

def vCap (r : ℕ) (X : Arm) : ℝ := p X * (r / (s X * (s X + r)))

lemma vCap_nonneg (r : ℕ) (X : Arm) : 0 ≤ vCap r X := by
  have hp := p_pos X
  have hs := s_pos X
  unfold vCap
  positivity

lemma vCap_step (r : ℕ) (X : Arm) (q : ℝ) :
    E X ((p (W X)-q)^2+vCap r (W X)) ((p (D X)-q)^2+vCap r (D X)) ≤
      (p X-q)^2+vCap (r+1) X := by
  let C := (r:ℝ) / ((s X+1)*(s X+1+r))
  have hi := mix_sq 1 (-q) C (p X) (p (W X)) (p (D X)) (p_avg X)
  have he : p (W X) - p (D X) = 1/(s X+1) := by
    rw [pW,pD,←sub_div]
    ring
  simp only [one_mul,one_pow,he,←sub_eq_add_neg] at hi
  unfold E vCap
  rw [sW,sD,Nat.cast_succ]
  refine hi.le.trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (variance_share (s_pos X) (Nat.cast_nonneg r) (p_nonneg X)) (p_nonneg X))

lemma tail_nonneg (r : ℕ) (X : Arm) (L : ℝ) : 0 ≤ tail r X.a X.b L := by
  induction r generalizing X with
  | zero => exact le_max_right _ _
  | succ r ih =>
    change 0 ≤ p X * tail r (W X).a (W X).b L + (1-p X) * tail r (D X).a (D X).b L
    exact add_nonneg (mul_nonneg (p_nonneg X) (ih (W X))) (mul_nonneg (q_nonneg X) (ih (D X)))

lemma J_tail (r : ℕ) (X B : Arm) : J r X B ≤ tail r X.a X.b (p B) := by
  induction r generalizing X with
  | zero => rw [J,G_zero]; rfl
  | succ r ih =>
    rw [J,G_succ]
    apply max_le _ (tail_nonneg _ _ _)
    have h0 : 0 ≤ negAvg r X B := (mul_nonneg (p_nonneg B) (F_nonneg r X (W B))).trans
      (F_cost r X B)
    refine (sub_le_self _ h0).trans ?_
    exact E_le X (ih (W X)) (ih (D X))

lemma quad_transfer {x y d v : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hv : 0 ≤ v)
    (hy : 4*y*(y-d) ≤ v) : 4*x*(x-d) ≤ v := by
  rcases le_or_gt x d with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)).trans hv
  · refine le_trans ?_ hy
    have hy' := hx.trans hxy
    gcongr

lemma quad_tail (r : ℕ) (X : Arm) (L : ℝ) :
    4 * tail r X.a X.b L * (tail r X.a X.b L - (p X-L)) ≤ vCap r X := by
  let H := tail r X.a X.b L
  let t := 2*H-(p X-L)
  have h : ∀ z : ℝ, 4*t*max (z-L) 0 ≤ (1*z+(t-L))^2 := by
    intro z
    rcases le_or_gt 0 (z-L) with hz|hz
    · rw [max_eq_left hz]
      nlinarith only [sq_nonneg (z-L-t)]
    · rw [max_eq_right hz.le,mul_zero]
      exact sq_nonneg _
  have e := tail_quad r X.ha X.hb h
  change 4*t*H ≤ (1*p X+(t-L))^2 + 1^2 * p X * ((r:ℝ)/(s X*(s X+r))) at e
  change 4*H*(H-(p X-L)) ≤ vCap r X
  unfold vCap
  dsimp only [t] at e
  linarith only [e]

lemma J_quad (r : ℕ) (X B : Arm) :
    4*J r X B*(J r X B-(p X-p B)) ≤ vCap r X :=
  quad_transfer (J_nonneg r X B) (J_tail r X B) (vCap_nonneg r X) (quad_tail r X (p B))

structure Higher (X Z : Arm) : Prop where
  mass : s Z = s X
  success : Z.a = X.a + 1

lemma Higher.win {X Z : Arm} (h : Higher X Z) : Higher (W X) (W Z) := by
  constructor
  · rw [sW,sW,h.mass]
  · change Z.a+1 = X.a+1+1
    rw [h.success]

lemma Higher.fail {X Z : Arm} (h : Higher X Z) : Higher (D X) (D Z) := by
  constructor
  · rw [sD,sD,h.mass]
  · exact h.success

lemma Higher.gap {X Z : Arm} (h : Higher X Z) (r : ℕ) (B : Arm) :
    G r X B ≤ G r Z B := by
  have hm := h.mass
  unfold s at hm
  exact G_mono r B (by linarith only [h.success]) (by linarith only [h.success,hm])

lemma Higher.Jle {X Z : Arm} (h : Higher X Z) (r : ℕ) (B : Arm) :
    J r X B ≤ J r Z B := max_le_max (h.gap r B) le_rfl

lemma Higher.mean {X Z : Arm} (h : Higher X Z) : p Z - p X = 1 / s X := by
  unfold p
  rw [h.mass,h.success,←sub_div]
  ring

lemma Higher.diff {X Z : Arm} (h : Higher X Z) (r : ℕ) (B : Arm) :
    E X (J r (W Z) B - J r (W X) B) (J r (D Z) B - J r (D X) B)
    ≤ G (r+1) Z B - G (r+1) X B := by
  have h₀ : p X ≤ p Z := sub_nonneg.mp
    (h.mean.symm ▸ (div_nonneg zero_le_one (s_pos X).le) : 0 ≤ p Z-p X)
  have h₁ : negAvg r Z B ≤ negAvg r X B := by
    exact E_le B (max_le_max (neg_le_neg (h.gap r (W B))) le_rfl)
      (max_le_max (neg_le_neg (h.gap r (D B))) le_rfl)
  rw [G_succ,G_succ]
  unfold posAvg E
  linarith only [h₁,mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr (J_order r Z B))]

lemma survival_lift (r : ℕ) {X Z : Arm} (h : Higher X Z) (B : Arm) (t : ℝ)
    (ht : 0 ≤ t) :
    2*t*J r X B ≤ (p X-p B)^2 + vCap r X +
      t^2*(s X + r)*(J r Z B - J r X B) := by
  induction r generalizing X Z with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    rcases le_or_gt 0 (G 0 X B) with hg|hg
    · rw [J_eq 0 hg, J_eq 0 (hg.trans (h.gap 0 B)),G_zero,G_zero]
      have he : s X*(p Z - p X) = 1 := by rw [h.mean,mul_one_div,div_self (s_pos X).ne']
      linarith only [sq_nonneg (t-(p X-p B)), vCap_nonneg 0 X,
        congrArg (fun z : ℝ => t^2*z) he]
    · have hJ : J 0 X B = 0 := max_eq_right hg.le
      rw [hJ,mul_zero,sub_zero]
      exact add_nonneg (add_nonneg (sq_nonneg _) (vCap_nonneg _ _))
        (mul_nonneg (mul_nonneg (sq_nonneg _) (s_pos X).le) (J_nonneg _ _ _))
  | succ r ih =>
    have hn := J_nonneg (r+1) Z B
    have hs := s_pos X
    rcases le_or_gt 0 (G (r+1) X B) with hg|hg
    · have hJ : J (r+1) X B ≤ E X (J r (W X) B) (J r (D X) B) := by
        rw [J_eq _ hg,G_succ]
        exact sub_le_self _ ((mul_nonneg (p_nonneg B) (F_nonneg r X (W B))).trans
          (F_cost r X B))
      have hΔ := h.diff r B
      rw [← J_eq _ hg, ← J_eq _ (hg.trans (h.gap _ B))] at hΔ
      have hcomb := E_le X (ih h.win) (ih h.fail)
      rw [sW,sD] at hcomb
      have hv := vCap_step r X (p B)
      have hd := mul_le_mul_of_nonneg_left hΔ (show 0 ≤ t^2*(s X+1+r) by positivity)
      have hM := mul_le_mul_of_nonneg_left hJ (show 0 ≤ 2*t by positivity)
      rw [Nat.cast_succ]
      unfold E at hcomb hd hv hM
      linarith only [hd,hv,hM,hcomb]
    · have hJ : J (r+1) X B = 0 := max_eq_right hg.le
      rw [hJ,mul_zero,sub_zero]
      exact add_nonneg (add_nonneg (sq_nonneg _) (vCap_nonneg _ _))
        (mul_nonneg (by positivity) hn)

lemma quadratic_cost {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ t → 2*t*x ≤ b+t^2*a) : x^2 ≤ a*b := by
  rcases ha.eq_or_lt with he|ha
  · subst a
    have hb := h 0 le_rfl
    by_cases h0 : x = 0
    · simp [h0]
    have hh := h ((b+1)/x) (div_nonneg (by linarith only [hb]) hx)
    rw [mul_zero,add_zero,mul_assoc,div_mul_cancel₀ _ h0] at hh
    linarith only [hh,hb]
  · have hh := h (x/a) (div_nonneg hx ha.le)
    field_simp at hh
    linarith only [hh]

lemma survival (r : ℕ) {X Z : Arm} (h : Higher X Z) (B : Arm) :
    (J r X B)^2 ≤ (s X + r)*(J r Z B-J r X B)*((p X-p B)^2+vCap r X) := by
  have hs := s_pos X
  apply quadratic_cost (J_nonneg _ _ _) (mul_nonneg (by positivity)
    (sub_nonneg.mpr (h.Jle r B)))
  intro t ht
  rw [←mul_assoc (t^2)]
  exact survival_lift r h B t ht

end
end BerryUniform

/- Curve -/

namespace BerryUniform
noncomputable section

def curve (S i : ℝ) : ℝ := i / (S * (S + i/2))

lemma curve_pos {S i : ℝ} (hS : 0 < S) (hi : 0 ≤ i) : 0 ≤ curve S i := by
  unfold curve
  positivity

lemma curve_mono {S i r : ℝ} (hS : 0 < S) (hi : 0 ≤ i) (hr : i ≤ r) :
    curve S i ≤ curve S r := by
  have hr' := hi.trans hr
  unfold curve
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg S)]

lemma curve_tangent {S i x : ℝ} (hS : 0 < S) (hi : 0 ≤ i) (hx : 0 ≤ x) :
    curve S i ≤ curve S x + (1/(S+x/2)^2) * (i-x) := by
  have gt : 0 < (S+x/2)^2 := by positivity
  have hn := div_nonneg (sq_nonneg (x-i))
    (show 0 ≤ 2*(S+i/2)*(S+x/2)^2 by positivity)
  have he : curve S x + (1/(S+x/2)^2)*(i-x)-curve S i =
      (x-i)^2 / (2*(S+i/2)*(S+x/2)^2) := by
    unfold curve
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ hn)

lemma reciprocal_move {x a S : ℝ} (hS : 0 < S) (ha : S ≤ a) (hx : a ≤ x) :
    1/a - 1/x ≤ 1/S - 1/(S+(x-a)) := by
  have ga := hS.trans_le ha
  have gx := ga.trans_le hx
  have hn := sub_nonneg.mpr hx
  rw [show 1/a - 1/x = (x-a)/(a*x) by field_simp,
    show 1/S - 1/(S+(x-a)) = (x-a)/(S*(S+(x-a))) by field_simp; ring]
  gcongr
  linarith only [ha]

lemma reciprocal_two {S u v : ℝ} (hS : 0 < S) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1/S - 1/(S+u))+(1/S - 1/(S+v)) ≤ curve S (u+v) := by
  have hn := div_nonneg (sq_nonneg (u-v))
    (show 0 ≤ (S+u)*(S+v)*(2*S+(u+v)) by positivity)
  have he : curve S (u+v)-((1/S - 1/(S+u))+(1/S - 1/(S+v))) =
      (u-v)^2 / ((S+u)*(S+v)*(2*S+(u+v))) := by
    unfold curve
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ hn)

lemma reciprocal_pair {S a b x y i : ℝ} (hS : 0 < S) (ha : S ≤ a) (hb : S ≤ b)
    (hx : a ≤ x) (hy : b ≤ y) (hi : x+y=a+b+i) :
    (1/a - 1/x)+(1/b - 1/y) ≤ curve S i := by
  refine (add_le_add (reciprocal_move hS ha hx) (reciprocal_move hS hb hy)).trans ?_
  have h := reciprocal_two hS (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  rwa [show x-a+(y-b)=i by linarith only [hi]] at h

def Ly (a b t : ℝ) (X Y : Arm) : ℝ :=
  (p Y-p X+t)^2 - (p X*(1/a-1/s X) + p Y*(1/b-1/s Y))

lemma ly_reward (a b S r i t : ℝ) (X Y : Arm) (hS : 0 < S)
    (ha : S ≤ a) (hb : S ≤ b) (hx : a ≤ s X) (hy : b ≤ s Y) (hi : s X+s Y=a+b+i)
    (hl : 0 ≤ i) (hr : i ≤ r) :
    (4*t-curve S r) * max (p X) (p Y) ≤ Ly a b t X Y +
      (4*t-curve S r+curve S (r/2)+(1/(S+r/4)^2)*(i-r/2))*p X := by
  let m := max (p X) (p Y)
  have hp := p_nonneg X
  have hM : 0 ≤ m := hp.trans (le_max_left _ _)
  have hx' : 0 ≤ 1/a-1/s X := sub_nonneg.mpr
    (one_div_le_one_div_of_le (hS.trans_le ha) hx)
  have hy' : 0 ≤ 1/b-1/s Y := sub_nonneg.mpr
    (one_div_le_one_div_of_le (hS.trans_le hb) hy)
  have h₀ : p X*(1/a-1/s X)+p Y*(1/b-1/s Y) ≤ m*curve S i := by
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left (p X) (p Y)) hx')
      (mul_le_mul_of_nonneg_right (le_max_right (p X) (p Y)) hy')) ?_
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (reciprocal_pair hS ha hb hx hy hi) hM
  have h₁ : 4*t*(m-p X) ≤ (p Y-p X+t)^2 := by
    unfold m
    rcases le_total (p X) (p Y) with h|h
    · rw [max_eq_right h]
      nlinarith only [sq_nonneg (p Y-p X-t)]
    · rw [max_eq_left h,sub_self,mul_zero]
      exact sq_nonneg _
  have h₂ := mul_le_mul_of_nonneg_right (curve_mono hS hl hr)
    (sub_nonneg.mpr (show p X ≤ m from le_max_left _ _))
  have h₃ := curve_tangent hS hl (show 0 ≤ r/2 by linarith only [hl,hr])
  rw [show r/2/2=r/4 by ring] at h₃
  change _ * m ≤ _
  unfold Ly
  linarith only [h₀,h₁,h₂,mul_le_mul_of_nonneg_right h₃ hp]

lemma square_drop (X : Arm) (q : ℝ) :
    E X ((p (W X)-q)^2+p (W X)/(s X+1))
        ((p (D X)-q)^2+p (D X)/(s X+1)) ≤
      (p X-q)^2+p X/s X := by
  have hs := s_pos X
  have hdiff : p (W X) - p (D X) = 1/(s X+1) := by
    rw [pW,pD,←sub_div]
    ring
  have hsq := mix_sq 1 (-q) (1/(s X+1)) (p X) (p (W X)) (p (D X)) (p_avg X)
  simp only [one_mul,one_pow,hdiff,←sub_eq_add_neg] at hsq
  have h₀ : 1/(s X+1)+(1-p X)*(1/(s X+1))^2 ≤ 1/s X := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (show 1-p X ≤ 1 from sub_le_self _ (p_nonneg X)) (sq_nonneg _))) ?_
    field_simp
    linarith
  unfold E
  have h₁ := mul_le_mul_of_nonneg_left h₀ (p_nonneg X)
  simp only [div_eq_mul_inv] at hsq h₁ ⊢
  linarith only [hsq,h₁]

lemma ly_left (a b t : ℝ) (X Y : Arm) :
    E X (Ly a b t (W X) Y) (Ly a b t (D X) Y) ≤ Ly a b t X Y := by
  have hsq := square_drop X (p Y+t)
  unfold E Ly
  rw [sD,sW]
  unfold E at hsq
  linear_combination hsq - (1/a + 0) * p_avg X

lemma ly_right (a b t : ℝ) (X Y : Arm) :
    E Y (Ly a b t X (W Y)) (Ly a b t X (D Y)) ≤ Ly a b t X Y := by
  have hsq := square_drop Y (p X-t)
  unfold E Ly
  rw [sD,sW]
  unfold E at hsq
  linear_combination hsq - (1/b + 0) * p_avg Y

end
end BerryUniform

/- Adapt -/

namespace BerryUniform
noncomputable section

lemma E_control (A : Arm) {r x y X Y U V X₀ U₀ L c : ℝ} (hr : 0 ≤ r)
    (hx : L*x ≤ r*(X+c*U)) (hy : L*y ≤ r*(Y+c*V))
    (hX : E A X Y ≤ X₀) (hU : E A U V = U₀) :
    L * E A x y ≤ r*(X₀+c*U₀) := by
  have he := E_le A hx hy
  unfold E at he hX hU ⊢
  linear_combination he + r*hX + r*c*hU

lemma V_control (k : ℕ) {a b S r i t : ℝ} (X Y : Arm) (hS : 0 < S)
    (ha : S ≤ a) (hb : S ≤ b) (hx : a ≤ s X) (hy : b ≤ s Y) (hi : s X+s Y=a+b+i)
    (hl : 0 ≤ i) (hr : i+k=r) (ht : 0 ≤ 4*t-curve S r) :
    (4*t-curve S r) * V k X Y ≤
      k*(Ly a b t X Y+(4*t-curve S r+curve S (r/2)+(1/(S+r/4)^2)*(i/2))*p X) := by
  induction k generalizing X Y i with
  | zero =>
    change _ * (0 : ℝ) ≤ _
    rw [Nat.cast_zero,zero_mul,mul_zero]
  | succ k ih =>
    rw [Nat.cast_succ] at hr ⊢
    let L := 4*t-curve S r
    let C := curve S (r/2)
    let w := 1/(S+r/4)^2
    have hw : 0 ≤ w := by unfold w; positivity
    have hn := Nat.cast_nonneg (α:=ℝ) k
    have hi' : 0 ≤ i+1 := by linarith
    have hr' : i+1+(k:ℝ)=r := by linarith only [hr]
    have hrew := ly_reward a b S r i t X Y hS ha hb hx hy hi hl (by linarith only [hr,hn])
    have h₁ : L * E X (V k (W X) Y) (V k (D X) Y) ≤
        (k:ℝ)*(Ly a b t X Y+(L+C+w*((i+1)/2))*p X) := by
      exact E_control X hn
        (ih (W X) Y (by rw [sW]; linarith only [hx]) hy
          (by rw [sW]; linarith only [hi]) hi' hr')
        (ih (D X) Y (by rw [sD]; linarith only [hx]) hy
          (by rw [sD]; linarith only [hi]) hi' hr')
        (ly_left a b t X Y) (E_mean X)
    have h₂ : L * E Y (V k X (W Y)) (V k X (D Y)) ≤
        (k:ℝ)*(Ly a b t X Y+(L+C+w*((i+1)/2))*p X) := by
      exact E_control Y hn
        (ih X (W Y) hx (by rw [sW]; linarith only [hy])
          (by rw [sW]; linarith only [hi]) hi' hr')
        (ih X (D Y) hx (by rw [sD]; linarith only [hy])
          (by rw [sD]; linarith only [hi]) hi' hr')
        (ly_right a b t X Y) (E_const Y (p X))
    have hh : L * V (k+1) X Y ≤ L * max (p X) (p Y) +
        (k:ℝ)*(Ly a b t X Y+(L+C+w*((i+1)/2))*p X) := by
      rw [V_step]
      rcases le_total (leftV k X Y) (rightV k X Y) with h|h
      · rw [max_eq_right h,rightV,mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ht) h₂
      · rw [max_eq_left h,leftV,mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht) h₁
    change L * max (p X) (p Y) ≤ Ly a b t X Y+(L+C+w*(i-r/2))*p X at hrew
    change L * V (k+1) X Y ≤ ((k:ℝ)+1)*(Ly a b t X Y+(L+C+w*(i/2))*p X)
    have hx' := mul_nonneg hw (p_nonneg X)
    have he := congrArg (fun z : ℝ => w*p X*z) hr
    linarith only [hh,hrew,hx',he]

lemma V_average (k : ℕ) {S : ℝ} (X Y : Arm) (hS : 0 < S)
    (hx : S ≤ s X) (hy : S ≤ s Y) {m : ℝ} (hm : 0 ≤ m)
    (he : V k X Y = k*(p X+m)) (hk : 0 < (k:ℝ)) :
    4*m*(m-(p Y-p X)) ≤ curve S (k/2)*p X+curve S k*m := by
  let t := 2*m-(p Y-p X)
  have hc : (4*t-curve S k)*m ≤ (p Y-p X+t)^2+curve S (k/2)*p X := by
    rcases le_or_gt 0 (4*t-curve S k) with ht|ht
    · have h := V_control k (a:=s X) (b:=s Y) (i:=0) X Y hS hx hy le_rfl le_rfl
        (by ring) le_rfl (zero_add _) ht
      rw [he,Ly] at h
      apply le_of_mul_le_mul_left _ hk
      linarith only [h]
    · exact (mul_nonpos_of_nonpos_of_nonneg ht.le hm).trans (add_nonneg (sq_nonneg _)
        (mul_nonneg (curve_pos hS (by positivity)) (p_nonneg X)))
  unfold t at hc
  linarith only [hc]

lemma V_baseline (k : ℕ) (X Y : Arm) : (k:ℝ)*p X ≤ V k X Y := by
  induction k generalizing X with
  | zero => rw [Nat.cast_zero,zero_mul]; exact le_rfl
  | succ k ih =>
    rw [Nat.cast_succ]
    refine le_trans ?_ (V_left k X Y)
    refine le_trans ?_ (add_le_add le_rfl (E_le X (ih (W X)) (ih (D X))))
    unfold E
    linear_combination -(k:ℝ) * p_avg X

lemma adaptive (k : ℕ) {S : ℝ} (X Y : Arm) (hS : 0 < S)
    (hx : S ≤ s X) (hy : S ≤ s Y) :
    ∃ W₀ : ℝ, 0 ≤ W₀ ∧ S*(V k X Y-k*p X) = k*W₀ ∧
    4*W₀*(W₀-(S*(p Y-p X)+k/(4*S+2*k))) ≤ k*(S*p X)/(2*S+k/2) := by
  rcases Nat.eq_zero_or_pos k with h|h
  · subst k
    refine ⟨0,le_rfl,?_,?_⟩
    · change S*((0:ℝ)-_)=_
      simp
    · simp
  have hk : 0 < (k:ℝ) := by exact_mod_cast h
  let m := (V k X Y-k*p X)/k
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr (V_baseline _ _ _)) hk.le
  have he : V k X Y = k*(p X+m) := by
    unfold m
    field_simp
    ring
  refine ⟨S*m,mul_nonneg hS.le hm,by rw [he]; ring,?_⟩
  have hv := V_average k X Y hS hx hy hm he hk
  have h₁ : S*curve S k = 4*((k:ℝ)/(4*S+2*k)) := by
    unfold curve
    field_simp
    ring
  have h₂ : S^2*curve S (k/2)*p X = k*(S*p X)/(2*S+k/2) := by
    unfold curve
    field_simp
  rw [← h₂]
  linear_combination S^2 * hv + S*m*h₁

end
end BerryUniform

/- Scalar -/

namespace BerryTwo
noncomputable section

/- Homogeneous parameters for the terminal estimate. The four coordinates
   a, p, j, k denote inverse success mass, first mean, scaled mass difference
   and scaled excess of the second mean. -/
structure Data where
  a : ℝ
  p : ℝ
  j : ℝ
  k : ℝ
  m : ℝ
  X : ℝ
  Z : ℝ
  A : ℝ
  B : ℝ
  T : ℝ

namespace Data
def R (v : Data) := 1+2*v.a*v.p
def f (v : Data) := 1+v.a*v.k/v.R
def C (v : Data) := (1+v.a*v.p)*v.f
def g (v : Data) := v.R/(1+v.a*(v.j+v.p))
def d (v : Data) := v.k+2*v.p
def D (v : Data) := v.d+(1-v.p*v.f)*v.g
def lam (v : Data) := v.p*(1+2*v.a)/(1+v.a*v.p)
def shift (v : Data) := v.a*v.m/(4*v.R+2*(v.a*v.m))
def vb (v : Data) := (1+v.a)*v.m/(v.R+v.a*v.m)
def vt (v : Data) := v.g^2*(1+v.a*v.D)*v.m/(v.R+v.a*v.g*v.m)
def vx (v : Data) := v.m*(1+v.a*v.D)/(2*v.R+v.a*v.m/2)
def vz (v : Data) := v.m*(1+2*v.a)/(2*v.R+v.a*v.m/2)
def moment (v : Data) := (1-v.d)^2+v.vb
end Data

structure Valid (v : Data) : Prop where
  a0 : 0 ≤ v.a
  a1 : v.a ≤ 1
  p0 : 0 ≤ v.p
  p1 : v.p ≤ 2/5
  jp : v.p < v.j
  k0 : 0 ≤ v.k
  m0 : 0 ≤ v.m
  m1 : v.m+v.j+2*v.p ≤ 2
  m2 : v.m+2*v.p ≤ 1+v.k*(1+v.a*v.j)/v.R
  pf : v.p*v.f ≤ 1
  X0 : 0 ≤ v.X
  Z0 : 0 ≤ v.Z
  B0 : 0 ≤ v.B
  T0 : 0 ≤ v.T
  bx : 4*v.X*(v.X-(1-v.D+v.shift)) ≤ v.vx
  bz : 4*v.Z*(v.Z-(v.D-2+v.shift)) ≤ v.vz
  bt : 4*v.T*(v.T-(v.D-2-v.lam)) ≤ v.vt
  bb : 4*v.B*(v.B-(1-v.d)) ≤ v.vb
  bF : v.C*(v.D-(v.p+v.m*v.X)/(1+v.a*v.p)) ≤ v.B
  aF : 2-v.d-v.m*v.f*v.Z ≤ v.A
  ab : v.B ≤ v.A
  survive : v.R * v.B^2 ≤ (v.R+v.a*v.m) * (v.A-v.B) * v.moment

def Bad (v : Data) : Prop := (1+v.a)*v.A - v.B < v.C*v.T

namespace Valid
variable {v : Data} (h : Valid v)
include h

lemma j0 : 0 ≤ v.j := h.p0.trans h.jp.le
lemma M2 : v.m ≤ 2 := by linarith only [h.m1,h.j0,h.p0]
lemma J2 : v.j ≤ 2 := by linarith only [h.m1,h.m0,h.p0]
lemma R1 : 1 ≤ v.R := by
  unfold Data.R
  linarith only [mul_nonneg h.a0 h.p0]
lemma R0 : 0 < v.R := one_pos.trans_le h.R1

lemma f1 : 1 ≤ v.f :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg h.a0 h.k0) h.R0.le)

lemma C1 : 1 ≤ v.C := by
  unfold Data.C
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (mul_nonneg h.a0 h.p0)) h.f1

lemma g0 : 0 ≤ v.g :=
  div_nonneg h.R0.le (add_nonneg zero_le_one (mul_nonneg h.a0 (add_nonneg h.j0 h.p0)))

lemma g1 : v.g ≤ 1 := by
  unfold Data.g
  rw [div_le_one (add_pos_of_pos_of_nonneg one_pos (mul_nonneg h.a0 (add_nonneg h.j0 h.p0)))]
  unfold Data.R
  linarith only [mul_le_mul_of_nonneg_left h.jp.le h.a0]

lemma d0 : 0 ≤ v.d := add_nonneg h.k0 (mul_nonneg (by norm_num) h.p0)
lemma dD : v.d ≤ v.D := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.pf) h.g0)
lemma D0 : 0 ≤ v.D := h.d0.trans h.dD

lemma shift4 : v.shift ≤ 1/4 := by
  have ha := h.a0
  have hm := h.m0
  have hr := h.R0
  have hb : v.a*v.m ≤ 1*2 := mul_le_mul h.a1 h.M2 hm zero_le_one
  unfold Data.shift
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [hb,h.R1]

lemma vb4 : v.vb ≤ 4 := by
  have ha := h.a0
  have hm := h.m0
  have hr := h.R0
  unfold Data.vb
  rw [div_le_iff₀ (by positivity)]
  have hh : v.a*v.m ≤ 1*2 := mul_le_mul h.a1 h.M2 hm zero_le_one
  linarith only [h.R1,h.M2,hh,mul_nonneg ha hm]

lemma vx1 : v.vx ≤ 1+v.D := by
  have ha := h.a0
  have hm := h.m0
  have hr := h.R0
  have hd := h.D0
  unfold Data.vx
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ 2*(1+v.D) := mul_le_mul h.M2 (add_le_add le_rfl
      (mul_le_of_le_one_left hd h.a1)) (by positivity) (by norm_num)
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [h.R1,mul_nonneg ha hm])
        (by positivity)

lemma k3 : v.k ≤ 3 := by
  by_contra! hbig
  have hd : 3 ≤ v.d := by unfold Data.d; linarith only [hbig,h.p0]
  have hD := hd.trans h.dD
  have hb : v.B ≤ 1/2 := by
    by_contra! hB
    have hu := mul_le_mul_of_nonneg_left hd h.B0
    nlinarith only [h.bb,h.vb4,hu,hB,sq_nonneg v.B]
  have hx : v.X ≤ 3/4 := by
    by_contra! hX
    have hu := mul_le_mul_of_nonneg_right h.shift4 h.X0
    have hw := mul_nonneg (sub_nonneg.mpr hX.le) (sub_nonneg.mpr hD)
    nlinarith only [h.bx,h.vx1,hu,hw,hD,hX,sq_nonneg (v.X-3/4)]
  have hm := mul_le_mul h.M2 hx h.X0 (by norm_num : (0:ℝ) ≤ 2)
  have he : (v.p+v.m*v.X)/(1+v.a*v.p) ≤ 2/5+2*(3/4) := by
    refine le_trans (div_le_self (add_nonneg h.p0 (mul_nonneg h.m0 h.X0))
      (le_add_of_nonneg_right (mul_nonneg h.a0 h.p0))) (add_le_add h.p1 hm)
  have hu : 1 ≤ v.D-(v.p+v.m*v.X)/(1+v.a*v.p) := by linarith only [hD,he]
  have hv := one_le_mul_of_one_le_of_one_le h.C1 hu
  linarith only [hv,h.bF,hb]

end Valid
end
end BerryTwo

/- Round -/

namespace BerryTwo

def sc : ℕ := 1073741824
def md (x y : ℕ) := x*y/sc
def mu (x y : ℕ) := x*y/sc+1
def dd (x y : ℕ) := x*sc/y
def du (x y : ℕ) := x*sc/y+1
def qok (x y v b : ℕ) : Bool :=
  decide (x ≤ b+y) && decide (4*b*x+v*sc ≤ 4*b*(b+y))

noncomputable section
def q (n : ℕ) : ℝ := (n:ℝ)/sc

lemma sc_pos : 0 < sc := by decide
lemma sc_pos_real : (0:ℝ) < sc := by exact_mod_cast sc_pos

lemma q_nonneg (n : ℕ) : 0 ≤ q n := div_nonneg (Nat.cast_nonneg _) sc_pos_real.le

lemma q_zero : q 0 = 0 := by simp [q]
lemma q_sc : q sc = 1 := div_self sc_pos_real.ne'

lemma q_le {m n : ℕ} : q m ≤ q n ↔ m ≤ n := by
  unfold q
  rw [div_le_div_iff_of_pos_right sc_pos_real]
  exact_mod_cast Iff.rfl

lemma q_lt {m n : ℕ} : q m < q n ↔ m < n := by
  unfold q
  rw [div_lt_div_iff_of_pos_right sc_pos_real]
  exact_mod_cast Iff.rfl

lemma q_add (a b : ℕ) : q (a+b) = q a+q b := by simp [q,add_div]
lemma q_two (a : ℕ) : q (2*a) = 2*q a := by rw [two_mul,q_add,two_mul]
lemma q_four (a : ℕ) : q (4*a) = 4*q a := by
  rw [show 4*a = 2*(2*a) by ring,q_two,q_two]
  ring

lemma q_max (a b : ℕ) : q (max a b) = max (q a) (q b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (q_le.mpr h)]
  · rw [max_eq_left h,max_eq_left (q_le.mpr h)]

lemma q_min (a b : ℕ) : q (min a b) = min (q a) (q b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (q_le.mpr h)]
  · rw [min_eq_right h,min_eq_right (q_le.mpr h)]

lemma q_sub (a b : ℕ) : q (a-b) = max (q a-q b) 0 := by
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h,q_zero,max_eq_right (sub_nonpos.mpr (q_le.mpr h))]
  · rw [max_eq_left (sub_nonneg.mpr (q_le.mpr h))]
    unfold q
    rw [Nat.cast_sub h,sub_div]

lemma cast_floor (n d : ℕ) : ((n/d:ℕ):ℝ)*d ≤ (n:ℝ) := by
  exact_mod_cast Nat.div_mul_le_self n d

lemma cast_ceiling (n : ℕ) {d : ℕ} (h : 0 < d) :
    (n:ℝ) ≤ ((n/d+1:ℕ):ℝ)*d := by
  have he := Nat.mod_add_div n d
  have hl := Nat.mod_lt n h
  have hh : n ≤ (n/d+1)*d := by
    rw [Nat.add_mul,one_mul,Nat.mul_comm (n/d)]
    omega
  exact_mod_cast hh

lemma q_md (a b : ℕ) : q (md a b) ≤ q a*q b := by
  have e := cast_floor (a*b) sc
  rw [Nat.cast_mul] at e
  have hs := sc_pos_real
  unfold q md
  rw [div_mul_div_comm]
  exact (div_le_div_iff₀ hs (mul_pos hs hs)).mpr (by linarith only [mul_le_mul_of_nonneg_right e hs.le])

lemma q_mu (a b : ℕ) : q a*q b ≤ q (mu a b) := by
  have e := cast_ceiling (a*b) sc_pos
  rw [Nat.cast_mul] at e
  have hs := sc_pos_real
  unfold q mu
  rw [div_mul_div_comm]
  exact (div_le_div_iff₀ (mul_pos hs hs) hs).mpr (by linarith only [mul_le_mul_of_nonneg_right e hs.le])

lemma q_dd (a b : ℕ) : q (dd a b) ≤ q a/q b := by
  by_cases hb : b=0
  · subst b; simp [dd,q]
  have e := cast_floor (a*sc) b
  rw [Nat.cast_mul] at e
  have hs := sc_pos_real
  have hp : (0:ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  unfold q dd
  rw [div_div_div_cancel_right₀ hs.ne']
  exact (div_le_div_iff₀ hs hp).mpr e

lemma q_du (a b : ℕ) : q a/q b ≤ q (du a b) := by
  by_cases hb : b=0
  · subst b; rw [q_zero,div_zero]; exact q_nonneg _
  have e := cast_ceiling (a*sc) (Nat.pos_of_ne_zero hb)
  rw [Nat.cast_mul] at e
  have hs := sc_pos_real
  have hp : (0:ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  unfold q du
  rw [div_div_div_cancel_right₀ hs.ne']
  exact (div_le_div_iff₀ hp hs).mpr e

lemma q_half (a : ℕ) : q (a/2) ≤ q a/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm,←q_two,q_le,Nat.mul_comm]
  exact Nat.div_mul_le_self a 2

lemma q_pos_add (a : ℕ) : 0 < q (sc+a) := by
  rw [q_add,q_sc]
  exact add_pos_of_pos_of_nonneg one_pos (q_nonneg _)

lemma qok_real {a b d v : ℕ} (h : qok a b v d = true) :
    q a-q b ≤ q d ∧ q v ≤ 4*q d*(q d-(q a-q b)) := by
  rw [qok,Bool.and_eq_true,decide_eq_true_iff,decide_eq_true_iff] at h
  constructor
  · rw [sub_le_iff_le_add,←q_add]
    exact q_le.mpr h.1
  · have hh : 4*(d:ℝ)*a+(v:ℝ)*sc ≤ 4*(d:ℝ)*((d:ℝ)+b) := by exact_mod_cast h.2
    have hs := sc_pos_real
    unfold q
    field_simp
    linarith only [hh]

lemma qok_bound {a b d v : ℕ} {u V x : ℝ}
    (h : qok a b v d = true) (hu : u ≤ q a-q b) (hV : V ≤ q v)
    (hx : 4*x*(x-u) ≤ V) : x ≤ q d := by
  obtain ⟨hl,hr⟩ := qok_real h
  by_contra! hgt
  have h₀ := q_nonneg d
  have h₁ := mul_le_mul_of_nonneg_right hu h₀
  have h₂ := mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr (hu.trans hl))
  have h₃ := mul_nonneg (sub_nonneg.mpr hgt.le) h₀
  nlinarith only [h₁,h₂,h₃,hr,hV,hx,sq_pos_of_pos (sub_pos.mpr hgt)]

end
end BerryTwo

/- Box -/

namespace BerryTwo

structure Box where
  a : ℕ
  A : ℕ
  p : ℕ
  P : ℕ
  j : ℕ
  J : ℕ
  k : ℕ
  K : ℕ

namespace Box
def rl (b : Box) := sc+2*md b.a b.p
def rh (b : Box) := sc+2*mu b.A b.P
def fl (b : Box) := sc+dd (md b.a b.k) b.rh
def fh (b : Box) := sc+du (mu b.A b.K) b.rl
def cl (b : Box) := md (sc+md b.a b.p) b.fl
def ch (b : Box) := mu (sc+mu b.A b.P) b.fh
def m (b : Box) := min (2*sc - (b.j+2*b.p))
  ((sc + du (mu b.K (sc+mu b.A b.J)) b.rl) - 2*b.p)
def gl (b : Box) := dd b.rl (sc+mu b.A (b.J+b.P))
def gh (b : Box) := min sc (du b.rh (sc+md b.a (b.j+b.p)))
def dl (b : Box) := b.k+2*b.p
def dh (b : Box) := b.K+2*b.P
def yl (b : Box) := b.dl+md (sc-mu b.P b.fh) b.gl
def yh (b : Box) := b.dh+mu (sc-md b.p b.fl) b.gh
def lam (b : Box) := dd (md b.p (sc+2*b.a)) (sc+mu b.A b.P)
def vb (b : Box) := du (mu (sc+b.A) b.m) (b.rl+md b.a b.m)
def vt (b : Box) := du (mu (mu (mu b.gh b.gh) (sc+mu b.A b.yh)) b.m)
  (b.rl+md (md b.a b.gl) b.m)
def shift (b : Box) :=
  du (mu b.A b.m) (4*b.rl+2*mu b.A b.m)
def vx (b : Box) := du (mu b.m (sc+mu b.A b.yh)) (2*b.rl+md b.a b.m/2)
def vz (b : Box) := du (mu b.m (sc+2*b.A)) (2*b.rl+md b.a b.m/2)
def cost (b : Box) (t : ℕ) := mu b.ch t
def lb (b : Box) (x : ℕ) :=
  md b.cl (b.yl - du (b.P + mu b.m x) (sc+md b.a b.p))
def la (b : Box) (z : ℕ) :=
  2*sc - (b.dh+mu (mu b.m b.fh) z)
def low (b : Box) (x z t : ℕ) :=
  max (b.lb x) (md (sc+b.a) (b.la z) - b.cost t)
def raw (b : Box) := max (sc-b.dl) (b.dh-sc)
def moment (b : Box) := b.vb + mu b.raw b.raw
def accept (b : Box) (x z t u : ℕ) : Bool :=
  let l := b.low x z t
  decide (u < l) || decide (b.cost t ≤ md b.a l) ||
  (decide (0 < b.moment) &&
    decide ((b.cost t - md b.a l)*(b.rh+mu b.A b.m)*b.moment*sc ≤ (sc+b.a)*b.rl*l*l))
def leaf (b : Box) (x z t u : ℕ) : Bool :=
  decide (b.J ≤ b.p) || decide (2*sc < b.j+2*b.p) ||
  (qok (sc+b.shift) b.yl b.vx x &&
   qok (b.yh+b.shift) (2*sc) b.vz z &&
   qok b.yh (2*sc+b.lam) b.vt t &&
   qok sc b.dl b.vb u && b.accept x z t u)

structure Has (b : Box) (v : Data) : Prop where
  a : q b.a ≤ v.a
  A : v.a ≤ q b.A
  p : q b.p ≤ v.p
  P : v.p ≤ q b.P
  j : q b.j ≤ v.j
  J : v.j ≤ q b.J
  k : q b.k ≤ v.k
  K : v.k ≤ q b.K

end Box

/- Ratios with the same nonnegative variable in the numerator and
   denominator are bounded without duplicating the interval width. -/
lemma ratio_upper {M m a x y b : ℝ} (hm : 0 ≤ m) (hM : m ≤ M)
    (hx : 0 < x) (hy : x ≤ y) (ha : 0 ≤ a) (hb : a ≤ b) :
    m/(y+b*m) ≤ M/(x+a*M) := by
  have hM' := hm.trans hM
  have hy' := hx.trans_le hy
  have hb' := ha.trans hb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul hM hy hx.le hM'
  linarith only [he,mul_le_mul_of_nonneg_right hb (mul_nonneg hm hM')]

lemma ratio_bound {M m r R l L c C : ℝ} (hm : 0 ≤ m) (hM : m ≤ M)
    (hr : 0 < r) (hR : r ≤ R) (hl : 0 ≤ l) (hL : l ≤ L)
    (hc : 0 ≤ c) (hC : c ≤ C) : c*m/(R+L*m) ≤ C*M/(r+l*M) := by
  rw [mul_div_assoc,mul_div_assoc]
  have h := ratio_upper hm hM hr hR hl hL
  have h' := hm.trans hM
  exact mul_le_mul hC h (by have := hr.trans_le hR; have := hl.trans hL; positivity) (hc.trans hC)


lemma quadratic_external {Q A B r m t a y x l e r₀ a₀ : ℝ}
    (hQ : (1+a)*A-B < Q) (hAB : B ≤ A) (ha : 0 ≤ a)
    (hb : 0 ≤ l) (hl : l ≤ B) (hr : 0 < r) (hm : 0 ≤ m)
    (hs : r*B^2 ≤ t*(A-B)*m) (ht : 0 < t)
    (he : e ≤ a*l) (hR : r₀ ≤ r) (hR₀ : 0 ≤ r₀) (hA : a₀ ≤ a) (_hA₀ : 0 ≤ a₀)
    (hy : m ≤ y) (hy0 : 0 < y) (hx : t ≤ x) :
    (1+a₀)*r₀*l*l < (Q-e)*x*y := by
  have hN := hb.trans hl
  have hU : 0 ≤ A-B := sub_nonneg.mpr hAB
  have hL : (1+a)*(A-B) < Q-e := by
    linarith only [hQ,mul_le_mul_of_nonneg_left hl ha,he]
  have ht0 := ht.trans_le hx
  calc
    (1+a₀)*r₀*l*l = (1+a₀)*(r₀*l^2) := by ring
    _ ≤ (1+a)*(r*B^2) := by gcongr
    _ ≤ (1+a)*(t*(A-B)*m) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (1+a)*(x*(A-B)*y) := by gcongr
    _ = (1+a)*(A-B)*x*y := by ring
    _ < (Q-e)*x*y := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hL ht0) hy0

end BerryTwo

/- Bounds -/

namespace BerryTwo

lemma mul_lo {i j : ℕ} {x y : ℝ} (h : q i ≤ x) (g : q j ≤ y) :
    q (md i j) ≤ x*y :=
  (q_md _ _).trans (mul_le_mul h g (q_nonneg _) ((q_nonneg _).trans h))

lemma mul_hi {i j : ℕ} {x y : ℝ} (h : x ≤ q i) (g : y ≤ q j) (hy : 0 ≤ y) :
    x*y ≤ q (mu i j) :=
  (mul_le_mul h g hy (q_nonneg _)).trans (q_mu _ _)

lemma div_lo {i j : ℕ} {x y : ℝ} (h : q i ≤ x) (g : y ≤ q j) (hy : 0 < y) :
    q (dd i j) ≤ x/y :=
  by
  refine (q_dd _ _).trans ?_
  rw [div_le_div_iff₀ (hy.trans_le g) hy]
  exact mul_le_mul h g hy.le ((q_nonneg _).trans h)

lemma div_hi {i j : ℕ} {x y : ℝ} (h : x ≤ q i) (g : q j ≤ y) (hy : 0 < q j) :
    x/y ≤ q (du i j) :=
  by
  refine le_trans ?_ (q_du _ _)
  rw [div_le_div_iff₀ (hy.trans_le g) hy]
  exact mul_le_mul h g hy.le (q_nonneg _)

lemma sub_lo {i j : ℕ} {x y : ℝ} (h : q i ≤ x) (g : y ≤ q j) (hy : y ≤ x) :
    q (i-j) ≤ x-y := by
  rw [q_sub]
  exact max_le (sub_le_sub h g) (sub_nonneg.mpr hy)

lemma sub_hi {i j : ℕ} {x y : ℝ} (h : x ≤ q i) (g : q j ≤ y) :
    x-y ≤ q (i-j) := by
  rw [q_sub]
  exact (sub_le_sub h g).trans (le_max_left _ _)

lemma q_two_hi {i : ℕ} {x : ℝ} (h : x ≤ q i) : 2*x ≤ q (2*i) := by
  rw [q_two]
  linarith only [h]

lemma q_two_lo {i : ℕ} {x : ℝ} (h : q i ≤ x) : q (2*i) ≤ 2*x := by
  rw [q_two]
  linarith only [h]

lemma q_plus_hi {i j : ℕ} {x y : ℝ} (h : x ≤ q i) (g : y ≤ q j) :
    x+y ≤ q (i+j) := by rw [q_add]; exact add_le_add h g
lemma q_plus_lo {i j : ℕ} {x y : ℝ} (h : q i ≤ x) (g : q j ≤ y) :
    q (i+j) ≤ x+y := by rw [q_add]; exact add_le_add h g

lemma q_one_hi {i : ℕ} {x : ℝ} (h : x ≤ q i) : 1+x ≤ q (sc+i) :=
  q_plus_hi q_sc.ge h
lemma q_one_lo {i : ℕ} {x : ℝ} (h : q i ≤ x) : q (sc+i) ≤ 1+x :=
  q_plus_lo q_sc.le h

lemma q_pos_left {i : ℕ} (j : ℕ) (h : 0 < q i) : 0 < q (i+j) := by
  rw [q_add]; exact add_pos_of_pos_of_nonneg h (q_nonneg _)

namespace Box
variable {b : Box} {v : Data}
lemma rl_pos (b : Box) : 0 < q b.rl := q_pos_add _

structure Within (b : Box) (v : Data) : Prop extends Has b v, Valid v

namespace Within
variable (h : Within b v)
include h

lemma Rlo : q b.rl ≤ v.R := by
  unfold Data.R
  rw [mul_assoc]
  exact q_one_lo (q_two_lo (mul_lo h.toHas.a h.toHas.p))

lemma Rhi : v.R ≤ q b.rh := by
  unfold Data.R
  rw [mul_assoc]
  exact q_one_hi (q_two_hi (mul_hi h.toHas.A h.toHas.P h.p0))

lemma flo : q b.fl ≤ v.f :=
  q_one_lo (div_lo (mul_lo h.toHas.a h.toHas.k) h.Rhi h.toValid.R0)
lemma fhi : v.f ≤ q b.fh :=
  q_one_hi (div_hi (mul_hi h.toHas.A h.toHas.K h.k0) h.Rlo b.rl_pos)
lemma Clo : q b.cl ≤ v.C :=
  mul_lo (q_one_lo (mul_lo h.toHas.a h.toHas.p)) h.flo
lemma Chi : v.C ≤ q b.ch :=
  mul_hi (q_one_hi (mul_hi h.toHas.A h.toHas.P h.p0)) h.fhi (zero_le_one.trans h.toValid.f1)

lemma mhi : v.m ≤ q b.m := by
  unfold Box.m
  rw [q_min]
  apply le_min
  · have hy := q_plus_lo h.toHas.j (q_two_lo h.toHas.p)
    have h₀ : (2:ℝ) ≤ q (2*sc) := by rw [q_two,q_sc, mul_one]
    exact (show v.m ≤ 2-(v.j+2*v.p) by linarith only [h.m1]).trans (sub_hi h₀ hy)
  · have hj := h.toValid.j0
    have h₀ := mul_hi h.toHas.K (q_one_hi (mul_hi h.toHas.A h.toHas.J hj))
      (add_nonneg zero_le_one (mul_nonneg h.a0 hj))
    exact (show v.m ≤ 1+v.k*(1+v.a*v.j)/v.R-2*v.p by linarith only [h.m2]).trans
      (sub_hi (q_one_hi (div_hi h₀ h.Rlo b.rl_pos)) (q_two_lo h.toHas.p))

lemma glo : q b.gl ≤ v.g :=
  div_lo h.Rlo (q_one_hi (mul_hi h.toHas.A (q_plus_hi h.toHas.J h.toHas.P)
    (add_nonneg h.toValid.j0 h.p0)))
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg h.a0 (add_nonneg h.toValid.j0 h.p0)))

lemma ghi : v.g ≤ q b.gh := by
  rw [Box.gh,q_min]
  exact le_min (h.toValid.g1.trans q_sc.ge)
    (div_hi h.Rhi (q_one_lo (mul_lo h.toHas.a (q_plus_lo h.toHas.j h.toHas.p))) (q_pos_add _))

lemma dlo : q b.dl ≤ v.d := q_plus_lo h.toHas.k (q_two_lo h.toHas.p)
lemma dhi : v.d ≤ q b.dh := q_plus_hi h.toHas.K (q_two_hi h.toHas.P)

lemma Dlo : q b.yl ≤ v.D :=
  q_plus_lo h.dlo (mul_lo (sub_lo q_sc.le (mul_hi h.toHas.P h.fhi (zero_le_one.trans h.toValid.f1))
    h.pf) h.glo)

lemma Dhi : v.D ≤ q b.yh :=
  q_plus_hi h.dhi (mul_hi (sub_hi q_sc.ge (mul_lo h.toHas.p h.flo)) h.ghi h.toValid.g0)

lemma lamlo : q b.lam ≤ v.lam :=
  div_lo (mul_lo h.toHas.p (q_one_lo (q_two_lo h.toHas.a)))
    (q_one_hi (mul_hi h.toHas.A h.toHas.P h.p0))
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg h.a0 h.p0))

end Within
end Box
end BerryTwo

/- Limits -/

namespace BerryTwo.Box.Within
variable {b : Box} {v : Data}
variable (h : Within b v)
include h

lemma vbHi : v.vb ≤ q b.vb := by
  have ha := h.a0
  exact (ratio_bound h.m0 h.mhi b.rl_pos h.Rlo (q_nonneg _) h.toHas.a (by positivity)
    (q_one_hi h.toHas.A)).trans
    (div_hi (q_mu _ _) (q_plus_lo le_rfl (q_md _ _)) (q_pos_left _ b.rl_pos))

lemma vtHi : v.vt ≤ q b.vt := by
  have ha := h.a0
  have hg := h.toValid.g0
  have hd := h.toValid.D0
  have hc := mul_hi (mul_hi h.ghi h.ghi hg)
    (q_one_hi (mul_hi h.toHas.A h.Dhi hd)) (by positivity)
  unfold Data.vt
  rw [sq]
  exact (ratio_bound h.m0 h.mhi b.rl_pos h.Rlo (q_nonneg _)
    (mul_lo h.toHas.a h.glo) (by positivity) hc).trans
    (div_hi (q_mu _ _) (q_plus_lo le_rfl (q_md _ _)) (q_pos_left _ b.rl_pos))

lemma shiftHi : v.shift ≤ q b.shift := by
  have h4 : 0 < q (4*b.rl) := by rw [q_four]; exact mul_pos (by norm_num) b.rl_pos
  have hu : q (4*b.rl) ≤ 4*v.R := by
    rw [q_four]; exact mul_le_mul_of_nonneg_left h.Rlo (by norm_num)
  exact (ratio_upper (mul_nonneg h.a0 h.m0) (mul_hi h.toHas.A h.mhi h.m0)
    h4 hu (by norm_num : (0:ℝ) ≤ 2) le_rfl).trans
    (div_hi le_rfl (q_plus_lo le_rfl (q_two_lo le_rfl)) (q_pos_left _ h4))

lemma vRatio {c : ℝ} {C : ℕ} (hc : 0 ≤ c) (hC : c ≤ q C) :
    v.m*c/(2*v.R+v.a*v.m/2) ≤ q (du (mu b.m C) (2*b.rl+md b.a b.m/2)) := by
  have h2 : 0 < q (2*b.rl) := by rw [q_two]; exact mul_pos (by norm_num) b.rl_pos
  rw [mul_comm v.m c,show v.a*v.m/2=v.a/2*v.m by ring]
  refine (ratio_bound h.m0 h.mhi h2 (q_two_lo h.Rlo)
    (div_nonneg (q_nonneg b.a) (by norm_num : (0:ℝ) ≤ 2)) (div_le_div_of_nonneg_right h.toHas.a (by norm_num)) hc hC).trans ?_
  rw [mul_comm (q C),show q b.a/2*q b.m=q b.a*q b.m/2 by ring]
  exact div_hi (q_mu _ _) (q_plus_lo le_rfl ((q_half _).trans (div_le_div_of_nonneg_right (q_md _ _) (by norm_num))))
    (q_pos_left _ h2)

lemma vxHi : v.vx ≤ q b.vx := by
  have ha := h.a0
  have hd := h.toValid.D0
  exact h.vRatio (by positivity) (q_one_hi (mul_hi h.toHas.A h.Dhi hd))

lemma vzHi : v.vz ≤ q b.vz := by
  have ha := h.a0
  exact h.vRatio (by positivity) (q_one_hi (q_two_hi h.toHas.A))

lemma momentHi : v.moment ≤ q b.moment := by
  have hup : 1-v.d ≤ q b.raw := by
    rw [Box.raw,q_max]
    exact (sub_hi q_sc.ge h.dlo).trans (le_max_left _ _)
  have hlo : v.d-1 ≤ q b.raw := by
    rw [Box.raw,q_max]
    exact (sub_hi h.dhi q_sc.le).trans (le_max_right _ _)
  have hh : (1-v.d)^2 ≤ q b.raw*q b.raw := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hup) (sub_nonneg.mpr hlo)]
  rw [Data.moment,add_comm]
  exact q_plus_hi h.vbHi (hh.trans (q_mu _ _))

end BerryTwo.Box.Within

/- Tree -/

namespace BerryTwo

namespace Box
def aL (b : Box) : Box := {b with A := (b.a+b.A)/2}
def aR (b : Box) : Box := {b with a := (b.a+b.A)/2}
def pL (b : Box) : Box := {b with P := (b.p+b.P)/2}
def pR (b : Box) : Box := {b with p := (b.p+b.P)/2}
def jL (b : Box) : Box := {b with J := (b.j+b.J)/2}
def jR (b : Box) : Box := {b with j := (b.j+b.J)/2}
def kL (b : Box) : Box := {b with K := (b.k+b.K)/2}
def kR (b : Box) : Box := {b with k := (b.k+b.K)/2}

def Clear (b : Box) : Prop := ∀ v : Data, Valid v → Has b v → ¬ Bad v

lemma splitA (b : Box) (l : b.aL.Clear) (r : b.aR.Clear) : b.Clear := by
  intro v hv h
  rcases le_total v.a (q ((b.a+b.A)/2)) with u|u
  · exact l v hv {h with A := u}
  · exact r v hv {h with a := u}

lemma splitP (b : Box) (l : b.pL.Clear) (r : b.pR.Clear) : b.Clear := by
  intro v hv h
  rcases le_total v.p (q ((b.p+b.P)/2)) with u|u
  · exact l v hv {h with P := u}
  · exact r v hv {h with p := u}

lemma splitJ (b : Box) (l : b.jL.Clear) (r : b.jR.Clear) : b.Clear := by
  intro v hv h
  rcases le_total v.j (q ((b.j+b.J)/2)) with u|u
  · exact l v hv {h with J := u}
  · exact r v hv {h with j := u}

lemma splitK (b : Box) (l : b.kL.Clear) (r : b.kR.Clear) : b.Clear := by
  intro v hv h
  rcases le_total v.k (q ((b.k+b.K)/2)) with u|u
  · exact l v hv {h with K := u}
  · exact r v hv {h with k := u}

end Box

inductive Cover where
  | leaf (x z t u : ℕ)
  | cutA (l r : Cover)
  | cutP (l r : Cover)
  | cutJ (l r : Cover)
  | cutK (l r : Cover)

def check : Cover → Box → Bool
  | .leaf x z t u, b => b.leaf x z t u
  | .cutA l r,b => check l b.aL && check r b.aR
  | .cutP l r,b => check l b.pL && check r b.pR
  | .cutJ l r,b => check l b.jL && check r b.jR
  | .cutK l r,b => check l b.kL && check r b.kR

def SoundLeaves : Prop := ∀ b : Box, ∀ x z t u : ℕ, b.leaf x z t u = true → b.Clear

lemma check_sound (H : SoundLeaves) (t : Cover) (b : Box) (hc : check t b = true) : b.Clear := by
  induction t generalizing b with
  | leaf x z t u => exact H b x z t u hc
  | cutA l r ihl ihr =>
    rw [check,Bool.and_eq_true] at hc
    exact b.splitA (ihl _ hc.1) (ihr _ hc.2)
  | cutP l r ihl ihr =>
    rw [check,Bool.and_eq_true] at hc
    exact b.splitP (ihl _ hc.1) (ihr _ hc.2)
  | cutJ l r ihl ihr =>
    rw [check,Bool.and_eq_true] at hc
    exact b.splitJ (ihl _ hc.1) (ihr _ hc.2)
  | cutK l r ihl ihr =>
    rw [check,Bool.and_eq_true] at hc
    exact b.splitK (ihl _ hc.1) (ihr _ hc.2)

end BerryTwo

/- Leaves -/

namespace BerryTwo
namespace Box.Within
variable {b : Box} {v : Data}
variable (h : Within b v)
include h

lemma lbLo {x : ℕ} (hx : v.X ≤ q x) : q (b.lb x) ≤ v.B := by
  let I := du (b.P + mu b.m x) (sc+md b.a b.p)
  have hi : (v.p+v.m*v.X)/(1+v.a*v.p) ≤ q I :=
    div_hi (q_plus_hi h.toHas.P (mul_hi h.mhi hx h.X0))
      (q_one_lo (mul_lo h.toHas.a h.toHas.p)) (q_pos_add _)
  have ho : v.C*(q b.yl-q I) ≤ v.B :=
    (mul_le_mul_of_nonneg_left (sub_le_sub h.Dlo hi)
      (zero_le_one.trans h.toValid.C1)).trans h.bF
  unfold lb
  refine (q_md _ _).trans ?_
  change q b.cl * q (b.yl-I) ≤ v.B
  rw [q_sub]
  rcases le_total (q b.yl-q I) 0 with hh|hh
  · rw [max_eq_right hh,mul_zero]
    exact h.B0
  · rw [max_eq_left hh]
    exact (mul_le_mul_of_nonneg_right h.Clo hh).trans ho

lemma laLo {z : ℕ} (hz : v.Z ≤ q z) : q (b.la z) ≤ v.A := by
  have hh := q_plus_hi h.dhi (mul_hi (mul_hi h.mhi h.fhi
    (zero_le_one.trans h.toValid.f1)) hz h.Z0)
  rw [la,q_sub,q_two,q_sc]
  exact max_le (by linarith only [hh,h.aF]) (h.B0.trans h.ab)

lemma costHi {t : ℕ} (ht : v.T ≤ q t) : v.C*v.T ≤ q (b.cost t) :=
  mul_hi h.Chi ht h.T0

lemma lowLo {x z t : ℕ} (hx : v.X ≤ q x) (hz : v.Z ≤ q z)
    (ht : v.T ≤ q t) (hbad : Bad v) : q (b.low x z t) ≤ v.B := by
  have hh := mul_lo (q_one_lo h.toHas.a) (h.laLo hz)
  rw [low,q_max,q_sub]
  unfold Bad at hbad
  exact max_le (h.lbLo hx) (max_le (by linarith only [hbad,hh,h.costHi ht]) h.B0)

lemma gap {l t : ℕ} (hl : q l ≤ v.B) (ht : v.T ≤ q t)
    (hbad : Bad v) : q (md b.a l) < q (b.cost t) := by
  have hh := mul_lo h.toHas.a hl
  have hu := mul_le_mul_of_nonneg_left h.ab h.a0
  unfold Bad at hbad
  linarith only [hbad,hh,h.costHi ht,hu,h.ab]

omit h in
lemma scaled {c e x y a r l : ℕ} (he : e ≤ c)
    (h : (c-e)*x*y*sc ≤ (sc+a)*r*l*l) :
    (q c-q e)*q x*q y ≤ (1+q a)*q r*q l*q l := by
  have hh : ((c:ℝ)-e)*x*y*sc ≤ ((sc:ℝ)+a)*r*l*l := by
    have hh' : ((c-e:ℕ):ℝ)*x*y*sc ≤ ((sc:ℝ)+a)*r*l*l := by exact_mod_cast h
    rwa [Nat.cast_sub he] at hh'
  have hs := sc_pos_real
  unfold q
  field_simp
  linarith only [hh]

lemma exclude {x z t u : ℕ} (hx : v.X ≤ q x) (hz : v.Z ≤ q z)
    (ht : v.T ≤ q t) (hu : v.B ≤ q u) (ha : b.accept x z t u = true) : ¬ Bad v := by
  intro hbad
  have hl := h.lowLo hx hz ht hbad
  have he := h.gap hl ht hbad
  simp only [accept,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_iff] at ha
  rcases ha with (ha|ha)|⟨hm,ha⟩
  · exact (q_lt.mpr ha).not_ge (hl.trans hu)
  · exact he.not_ge (q_le.mpr ha)
  · have hm0 : 0 < q b.moment := q_zero ▸ q_lt.mpr hm
    have h₀ := h.a0
    have h₁ := h.m0
    have h₂ := h.toValid.R0
    have h₃ : 0 ≤ v.moment := by unfold Data.moment Data.vb; positivity
    have hb : (1+v.a)*v.A - v.B < q (b.cost t) :=
      lt_of_lt_of_le hbad (h.costHi ht)
    have hh := quadratic_external hb h.ab h.a0 (q_nonneg _) hl h.toValid.R0 h₃ h.survive
      (by positivity) (mul_lo h.toHas.a le_rfl) h.Rlo (q_nonneg _) h.toHas.a (q_nonneg _)
      h.momentHi hm0 (q_plus_hi h.Rhi (mul_hi h.toHas.A h.mhi h.m0))
    exact hh.not_ge (scaled (q_lt.mp he).le ha)

end Box.Within

theorem sound : SoundLeaves := by
  intro b x z t u hc v hv hg
  have h : b.Within v := ⟨hg,hv⟩
  simp only [Box.leaf,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_iff] at hc
  rcases hc with (hc|hc)|⟨⟨⟨⟨hx,hz⟩,ht⟩,hu⟩,ha⟩
  · exact False.elim (hv.jp.not_ge ((hg.J.trans (q_le.mpr hc)).trans hg.p))
  · have hh := q_lt.mpr hc
    rw [q_two,q_sc,q_add,q_two] at hh
    exact False.elim (by linarith only [hh,hg.j,hg.p,hv.m1,hv.m0])
  refine h.exclude (qok_bound hx ?_ h.vxHi hv.bx) (qok_bound hz ?_ h.vzHi hv.bz)
    (qok_bound ht ?_ h.vtHi hv.bt) (qok_bound hu ?_ h.vbHi hv.bb) ha
  · rw [q_add,q_sc]; linarith only [h.shiftHi,h.Dlo]
  · rw [q_add,q_two,q_sc]; linarith only [h.shiftHi,h.Dhi]
  · rw [q_add,q_two,q_sc]; linarith only [h.lamlo,h.Dhi]
  · rw [q_sc]; exact sub_le_sub_left h.dlo _

end BerryTwo

/- CoverProof -/

namespace BerryTwo
namespace CoverProof

def case0 : Cover := (.cutP (.cutA (.leaf 515982553 225510489 356154524 1358569216)
(.leaf 578092527 261282717 357286075 1351714571))
(.cutA (.leaf 469216439 219658928 334675772 1249994367)
(.leaf 521591045 251882253 333278249 1242917760)))

lemma case0_ok : check case0 ⟨0,268435456,0,107374182,0,268435456,0,201326592⟩ = true := by decide +kernel


def case1 : Cover := (.cutP (.leaf 411203544 249632826 390053614 1215411773)
(.leaf 392056162 247313883 379544897 1163186344))

lemma case1_ok : check case1 ⟨0,134217728,0,53687091,0,134217728,201326592,301989888⟩ = true := by decide +kernel


def case2 : Cover := (.cutA (.cutJ (.cutK (.leaf 348909521 242497825 392526055 1131546225)
(.cutP (.cutA (.leaf 320568490 241030579 397348721 1094897572)
(.leaf 331784759 252459010 397254119 1091642849))
(.leaf 325979953 253904288 404302332 1078375413)))
(.cutK (.leaf 350619762 242685733 392802201 1131809381)
(.cutP (.cutA (.leaf 321368056 241132425 397501832 1095045818)
(.leaf 333412548 252576510 397246929 1091924862))
(.cutA (.leaf 313228625 240551244 392366438 1070002250)
(.leaf 324797147 251836388 392232205 1066836290)))))
(.cutJ (.cutK (.leaf 371423824 263772983 392016252 1125644590)
(.leaf 362116466 283199458 416882065 1096570193))
(.cutK (.leaf 374954872 264173623 392692732 1126123219)
(.cutP (.leaf 359292374 276912022 408491311 1097117080)
(.leaf 350139332 275921577 403577068 1071972173)))))

lemma case2_ok : check case2 ⟨0,134217728,0,26843545,0,134217728,301989888,402653184⟩ = true := by decide +kernel


def case3 : Cover := (.cutA (.cutJ (.cutK (.leaf 331622798 240880635 382095420 1080638902)
(.cutP (.leaf 317890653 253230314 399103139 1053373260)
(.leaf 309866320 252539221 393863756 1028436137)))
(.cutK (.leaf 333233044 241073522 382376006 1080910832)
(.cutP (.leaf 319434930 253450894 399421856 1053684934)
(.leaf 311363990 252762716 394185049 1028752878))))
(.cutJ (.leaf 361942469 280925777 405497220 1083622255)
(.cutK (.leaf 355575305 261539075 381403376 1075074586)
(.leaf 347000038 281379801 406232738 1046887162))))

lemma case3_ok : check case3 ⟨0,134217728,26843545,53687091,0,134217728,301989888,402653184⟩ = true := by decide +kernel


def case4 : Cover := (.cutP (.leaf 418920693 250331636 391039110 1216325611)
(.leaf 399346256 248030871 380547186 1164130913))

lemma case4_ok : check case4 ⟨0,134217728,0,53687091,134217728,268435456,201326592,301989888⟩ = true := by decide +kernel


def case5 : Cover := (.cutA (.cutJ (.cutK (.leaf 352326881 242873584 393078242 1132072445)
(.cutP (.cutA (.leaf 322167048 241234254 397654911 1095194035)
(.leaf 335018130 252320406 395858610 1092206742))
(.cutA (.leaf 314003821 240654401 392520676 1070152849)
(.leaf 326363966 251770265 391549428 1067122743))))
(.cutK (.leaf 354030838 243061380 393354178 1132335417)
(.cutP (.cutA (.leaf 322965463 241336065 397807958 1095342221)
(.leaf 336621125 252066925 394477882 1092488488))
(.cutA (.leaf 314778474 240757540 392674881 1070303417)
(.leaf 327918797 251519653 390190882 1067409057)))))
(.cutJ (.cutK (.leaf 378433265 264193260 391980833 1126601398)
(.cutP (.leaf 362583805 276375025 405679955 1097663377)
(.leaf 353369260 275788490 402218288 1072527339)))
(.cutK (.leaf 381839888 263649152 389209812 1127079127)
(.leaf 372183081 283150734 414103829 1098209085))))

lemma case5_ok : check case5 ⟨0,134217728,0,26843545,134217728,268435456,301989888,402653184⟩ = true := by decide +kernel


def case6 : Cover := (.cutA (.cutJ (.cutK (.leaf 334840498 241266348 382656483 1081182658)
(.cutP (.leaf 320976884 253671395 399740433 1053996474)
(.leaf 312859464 252986129 394506198 1029069478)))
(.cutK (.leaf 336445126 241459113 382936849 1081454383)
(.cutP (.leaf 322516477 253891816 400058869 1054307879)
(.leaf 314352710 253209459 394827203 1029385937))))
(.cutJ (.cutK (.leaf 358883087 261948191 382075535 1075568978)
(.leaf 350199695 281853069 406990469 1047451440))
(.cutK (.leaf 362159660 262169179 382075813 1076062883)
(.leaf 353369316 282121705 407043997 1048015084))))

lemma case6_ok : check case6 ⟨0,134217728,26843545,53687091,134217728,268435456,301989888,402653184⟩ = true := by decide +kernel


def case7 : Cover := (.cutJ (.cutK (.leaf 477151435 300937813 405126705 1204661457)
(.cutP (.cutA (.leaf 409096964 305269367 417885287 1129307037)
(.leaf 432657041 325816347 418452929 1124401174))
(.cutA (.leaf 387732279 301859157 405450109 1078411953)
(.leaf 409191227 321198785 404886914 1073387570))))
(.cutK (.leaf 492943939 302519404 408014510 1206186381)
(.cutP (.cutA (.leaf 419877570 305003590 414624190 1130774725)
(.leaf 447075286 324715439 411965476 1126196336))
(.cutA (.leaf 398096762 303345456 407996773 1079929388)
(.leaf 423097500 322373902 405749348 1075245328)))))

lemma case7_ok : check case7 ⟨134217728,268435456,0,53687091,0,268435456,201326592,402653184⟩ = true := by decide +kernel


def case8 : Cover := (.cutJ (.cutK (.cutP (.leaf 373017778 244878021 368862018 1111065698)
(.leaf 354106103 242315513 357992993 1059061138))
(.cutP (.cutA (.cutJ (.cutK (.leaf 314592193 239179439 371499297 1029934419)
(.leaf 306749308 258248875 396443655 1003567269))
(.cutK (.leaf 316105212 239377606 371784540 1030215644)
(.leaf 308209334 258478501 396770617 1003889214)))
(.leaf 346374179 279065288 394741712 1033636574))
(.cutA (.leaf 308153524 257153000 385990883 990387538)
(.leaf 327746669 276654390 383086887 983329959))))
(.cutK (.cutP (.leaf 379890459 245614297 369881945 1112042996)
(.leaf 360571466 243072303 359031480 1060073346))
(.cutP (.cutA (.cutJ (.cutK (.leaf 317615748 239575706 372069668 1030496755)
(.leaf 309667120 258708037 397097427 1004211010))
(.cutK (.leaf 319123767 239773740 372354680 1030777753)
(.leaf 311122635 258937483 397424086 1004532657)))
(.leaf 352739739 280032631 396253862 1034783231))
(.cutA (.leaf 311067152 257624728 386655552 991042077)
(.leaf 333724017 277644229 384599152 984516392)))))

lemma case8_ok : check case8 ⟨0,134217728,53687091,107374182,0,268435456,201326592,402653184⟩ = true := by decide +kernel


def case9 : Cover := (.cutJ (.cutK (.leaf 429433970 292406457 380180324 1099856861)
(.cutP (.cutA (.leaf 366796540 298381804 392947554 1027720985)
(.leaf 386263861 316529127 391339696 1022570915))
(.leaf 374193779 318999144 401582600 991702367)))
(.cutK (.leaf 443485900 294046511 382973080 1101491489)
(.cutP (.cutA (.leaf 376539729 299895179 395462018 1029291128)
(.leaf 399451256 318616447 394957727 1024495052))
(.cutA (.leaf 355438648 296372296 382849492 978881900)
(.leaf 376240653 313918194 381337005 973967062)))))

lemma case9_ok : check case9 ⟨134217728,268435456,53687091,107374182,0,268435456,201326592,402653184⟩ = true := by decide +kernel


def case10 : Cover := (.cutP (.cutA (.leaf 533791839 226437884 357480473 1359724519)
(.leaf 612352927 261942445 356268964 1353669052))
(.cutA (.leaf 485285406 220637640 336049335 1251232237)
(.leaf 552765395 254017224 337265261 1245014790)))

lemma case10_ok : check case10 ⟨0,268435456,0,107374182,268435456,536870912,0,201326592⟩ = true := by decide +kernel


def case11 : Cover := (.cutP (.leaf 426558052 251029753 392023313 1217238379)
(.leaf 406564001 248747110 381548117 1165074302))

lemma case11_ok : check case11 ⟨0,134217728,0,53687091,268435456,402653184,201326592,301989888⟩ = true := by decide +kernel


def case12 : Cover := (.cutA (.cutJ (.cutK (.leaf 355731593 243249120 393630009 1132598295)
(.cutP (.cutA (.leaf 323763296 241437859 397960972 1095490378)
(.leaf 338221494 251816039 393104693 1092770101))
(.cutA (.leaf 315552578 240860660 392829052 1070453954)
(.leaf 329471155 251271628 388839745 1067695232))))
(.cutK (.leaf 357429108 243436803 393905735 1132861081)
(.cutP (.cutA (.leaf 324560541 241539635 398113953 1095638505)
(.leaf 339819203 251567723 391738991 1093051581))
(.cutA (.leaf 316326127 240963763 392983190 1070604459)
(.leaf 331021006 251026162 387495965 1067981269)))))
(.cutJ (.cutK (.leaf 385231511 263115514 386468620 1127556407)
(.leaf 375460754 282599624 411286023 1098754207))
(.leaf 398612824 282059491 408497779 1137076056)))

lemma case12_ok : check case12 ⟨0,134217728,0,26843545,268435456,402653184,301989888,402653184⟩ = true := by decide +kernel


def case13 : Cover := (.cutA (.cutJ (.cutK (.leaf 338046889 241651817 383217107 1081726005)
(.cutP (.leaf 324053677 254112158 400377164 1054619149)
(.leaf 315843694 253432706 395148064 1029702254)))
(.cutK (.leaf 339645755 241844461 383497254 1081997526)
(.cutP (.leaf 325588449 254332420 400695320 1054930285)
(.leaf 317332385 253655870 395468782 1030018430))))
(.cutJ (.cutK (.leaf 365351129 261644880 379412360 1076556302)
(.leaf 356454778 281579832 404305169 1048578093))
(.leaf 378619663 281068213 401618768 1086393466)))

lemma case13_ok : check case13 ⟨0,134217728,26843545,53687091,268435456,402653184,301989888,402653184⟩ = true := by decide +kernel


def case14 : Cover := (.cutP (.leaf 434113767 251727181 393006228 1218150082)
(.leaf 413707645 249462601 382547697 1166016514))

lemma case14_ok : check case14 ⟨0,134217728,0,53687091,402653184,536870912,201326592,301989888⟩ = true := by decide +kernel


def case15 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 359123346 243624431 394181358 1133123775)
(.cutP (.cutA (.leaf 325357193 241641394 398266902 1095786602)
(.leaf 341414215 251321950 390380724 1093332928))
(.cutA (.leaf 317099119 241066847 393137295 1070754933)
(.leaf 332568316 250783230 386159493 1068267167))))
(.cutK (.leaf 360814270 243812003 394456876 1133386377)
(.cutP (.cutA (.leaf 326153249 241743135 398419818 1095934669)
(.leaf 343006497 251078694 389029844 1093614143))
(.cutA (.leaf 317871547 241169912 393291366 1070905376)
(.leaf 334113054 250542807 384830278 1068552926)))))
(.leaf 405563175 281987699 406468275 1138145147))
(.cutA (.cutJ (.cutK (.leaf 341241687 242037044 383777293 1082268944)
(.cutP (.leaf 327120760 254552604 401013335 1055241286)
(.leaf 318818752 253878952 395789356 1030334466)))
(.cutK (.leaf 342834654 242229567 384057222 1082540260)
(.cutP (.cutA (.leaf 309670045 240582115 388124703 1045939855)
(.leaf 325311424 249989777 380568774 1043554649))
(.leaf 320302763 254101952 396109788 1030650361))))
(.leaf 385178044 281016348 399670573 1087497700)))

lemma case15_ok : check case15 ⟨0,134217728,0,53687091,402653184,536870912,301989888,402653184⟩ = true := by decide +kernel


def case16 : Cover := (.cutJ (.cutK (.leaf 508047809 302450644 405138503 1207705419)
(.cutP (.cutA (.leaf 430168951 302280611 402946557 1132236790)
(.leaf 460630982 320355220 394566372 1127980939))
(.cutA (.leaf 407797151 300650073 396617114 1081440824)
(.leaf 435870755 318053267 388784998 1077091903))))
(.cutK (.leaf 522335527 300033719 393998351 1209218614)
(.cutP (.cutA (.leaf 440302813 299737872 391756565 1133693274)
(.leaf 473892785 316395064 378241377 1129755092))
(.cutA (.leaf 417356605 298134178 385710876 1082946306)
(.leaf 448381593 314130455 372862764 1078927416)))))

lemma case16_ok : check case16 ⟨134217728,268435456,0,53687091,268435456,536870912,201326592,402653184⟩ = true := by decide +kernel


def case17 : Cover := (.cutJ (.cutK (.cutP (.leaf 386697853 246349759 370900447 1113018987)
(.leaf 366978224 243828206 360068466 1061084102))
(.cutP (.cutA (.cutJ (.cutK (.leaf 320629236 239971709 372639577 1031058639)
(.leaf 312575849 259166839 397750593 1004854156))
(.cutK (.leaf 322132124 240169611 372924360 1031339411)
(.leaf 314026733 259396106 398076950 1005175507)))
(.cutJ (.cutK (.leaf 345819122 260068649 371990738 1025753781)
(.leaf 337798069 280475817 396959608 998656702))
(.leaf 358968871 279994533 394377391 1035927254)))
(.cutA (.leaf 313971146 258096063 387319587 991695991)
(.leaf 339656625 278632331 386104398 985699966))))
(.cutK (.cutP (.leaf 393438313 247084409 371917529 1113993676)
(.leaf 373324836 244583224 361103957 1062093411))
(.cutP (.cutA (.cutJ (.cutK (.leaf 323632400 240367447 373209027 1031620071)
(.leaf 315475260 259625282 398403156 1005496710))
(.cutK (.leaf 325130032 240565218 373493581 1031900618)
(.leaf 316921401 259854370 398729212 1005817766)))
(.leaf 365145423 279964093 392513966 1037068656))
(.cutA (.leaf 316865279 258567009 387982988 992349283)
(.leaf 345478219 278824426 384985588 986880696)))))

lemma case17_ok : check case17 ⟨0,134217728,53687091,107374182,268435456,536870912,201326592,402653184⟩ = true := by decide +kernel


def case18 : Cover := (.cutJ (.cutK (.leaf 457203858 295682088 385727605 1103119369)
(.cutP (.cutA (.leaf 385861499 298923027 389875365 1030854851)
(.leaf 411649245 315646024 382549720 1026407311))
(.cutA (.leaf 364373693 297091750 382707713 980501035)
(.leaf 387976890 313124782 375846694 975948989))))
(.cutK (.leaf 470462433 296523937 385805728 1104740556)
(.cutP (.cutA (.leaf 394860990 296437193 379263826 1032412206)
(.leaf 423426916 311765489 367046805 1028307823))
(.cutA (.leaf 372828569 294639406 372402219 982113334)
(.leaf 399040480 309291733 360780158 977918406)))))

lemma case18_ok : check case18 ⟨134217728,268435456,53687091,107374182,268435456,536870912,201326592,402653184⟩ = true := by decide +kernel


def case19 : Cover := (.leaf 750679537 362410028 431554839 1367599997)

lemma case19_ok : check case19 ⟨268435456,536870912,0,107374182,0,268435456,0,201326592⟩ = true := by decide +kernel


def case20 : Cover := (.cutA (.cutJ (.cutK (.leaf 524668479 336914970 405897285 1196377525)
(.cutP (.leaf 482476068 369100301 438625149 1133056846)
(.leaf 456753038 362741861 423708236 1081883490)))
(.cutK (.leaf 548466696 339451431 411135283 1198331768)
(.cutP (.leaf 504617804 368585648 432596006 1135609147)
(.leaf 478356642 366110031 429795717 1084526227))))
(.cutJ (.cutK (.leaf 568870787 369761284 407728312 1189796537)
(.cutP (.leaf 523977605 403916472 439119549 1124467248)
(.leaf 493979253 394919254 421627552 1073138832)))
(.cutK (.leaf 600416554 373304530 415582380 1192063311)
(.cutP (.leaf 553065187 401541661 426830048 1127396422)
(.leaf 522499301 397609431 424594747 1076179247)))))

lemma case20_ok : check case20 ⟨268435456,536870912,0,53687091,0,268435456,201326592,402653184⟩ = true := by decide +kernel


def case21 : Cover := (.cutA (.cutJ (.cutK (.leaf 468321543 323864703 377050017 1091247278)
(.cutP (.leaf 431560339 356354977 408921132 1030892917)
(.leaf 406905602 349928183 394234017 980104801)))
(.cutK (.leaf 489466890 326457841 381944331 1093348775)
(.cutP (.leaf 451868696 359759924 414837368 1033631531)
(.leaf 425955357 353373762 399989341 982945155))))
(.cutJ (.cutK (.leaf 503847931 352030090 374637093 1084425354)
(.cutP (.leaf 464785357 385983362 404556822 1021982425)
(.leaf 436392553 377091301 387851501 971017054)))
(.cutK (.leaf 531859680 355609002 381803972 1086872129)
(.cutP (.leaf 491989460 390654251 413073483 1025140783)
(.leaf 461874423 381791852 396037386 974300619)))))

lemma case21_ok : check case21 ⟨268435456,536870912,53687091,107374182,0,268435456,201326592,402653184⟩ = true := by decide +kernel


def case22 : Cover := (.leaf 810048934 367563766 442617230 1371169929)

lemma case22_ok : check case22 ⟨268435456,536870912,0,107374182,268435456,536870912,0,201326592⟩ = true := by decide +kernel


def case23 : Cover := (.cutA (.cutJ (.cutK (.leaf 569763900 335120519 393604820 1200271365)
(.cutP (.leaf 524799813 362840573 409443612 1138136340)
(.leaf 497396538 360382457 407071055 1087142541)))
(.cutK (.leaf 589795126 329702468 372078335 1202196500)
(.cutP (.leaf 544240212 357797650 388099800 1140638838)
(.leaf 515769170 355356503 386109576 1089732877))))
(.cutJ (.cutK (.leaf 626956299 364510607 384009746 1194303476)
(.cutP (.leaf 578801413 392444125 393043609 1130280875)
(.leaf 546779870 388535322 391438431 1079172951)))
(.leaf 685348567 407745645 403933808 1210644822)))

lemma case23_ok : check case23 ⟨268435456,536870912,0,53687091,268435456,536870912,201326592,402653184⟩ = true := by decide +kernel


def case24 : Cover := (.cutA (.cutJ (.cutK (.leaf 509801942 329038940 386718329 1095433947)
(.cutP (.leaf 470493431 357786423 404027203 1036342256)
(.leaf 444104357 355041241 400293029 985755981)))
(.cutK (.leaf 527717496 323655061 366021297 1097503010)
(.cutP (.leaf 487824274 352786634 383482482 1039025575)
(.leaf 460420639 350077273 380200092 988537808))))
(.cutJ (.cutK (.leaf 557588903 355796090 378462900 1089289755)
(.cutP (.leaf 515483619 384489674 389085954 1028250209)
(.leaf 484921654 380294001 385968664 977532761)))
(.cutK (.leaf 579844573 347623941 349115338 1091678791)
(.leaf 559608468 400463139 399698280 1031311920))))

lemma case24_ok : check case24 ⟨268435456,536870912,53687091,107374182,268435456,536870912,201326592,402653184⟩ = true := by decide +kernel


def case25 : Cover := (.cutP (.cutA (.leaf 422425286 213171308 312399370 1141236382)
(.leaf 465815446 241881745 308784209 1133901004))
(.leaf 441655811 244689562 325394259 1057873115))

lemma case25_ok : check case25 ⟨0,268435456,107374182,214748365,0,268435456,0,201326592⟩ = true := by decide +kernel


def case26 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 335339450 239615423 346924860 1007185575)
(.leaf 316736700 236765406 335643560 955453840))
(.cutP (.cutA (.leaf 291643243 255754469 375026860 940542614)
(.leaf 309474066 274159714 371281042 933283081))
(.leaf 303894996 279949761 387973484 907419934)))
(.cutK (.cutP (.leaf 341408078 240394087 347982909 1008235078)
(.leaf 322419689 237567461 336722269 956543250))
(.cutP (.cutA (.leaf 294377064 256239736 375703310 941219871)
(.leaf 315075393 275173534 372795005 934511646))
(.leaf 309253962 281043918 389421467 908867001))))
(.cutJ (.cutK (.leaf 382888009 283412906 354801579 995455824)
(.cutP (.leaf 353634487 314921923 388765072 941394482)
(.leaf 333420653 310741757 375826184 891352171)))
(.cutK (.leaf 395277602 285120500 357515743 997215834)
(.cutP (.leaf 365376432 317173280 392165100 943705471)
(.leaf 344411414 313039815 379197812 893747845)))))

lemma case26_ok : check case26 ⟨0,268435456,107374182,161061273,0,268435456,201326592,402653184⟩ = true := by decide +kernel


def case27 : Cover := (.cutA (.cutJ (.leaf 0 0 0 0)
(.cutK (.leaf 315046286 247774364 339870246 905015187)
(.leaf 302646439 295032302 394784180 859574628)))
(.cutJ (.leaf 0 0 0 0)
(.cutK (.leaf 348466261 275639634 331498579 893462345)
(.leaf 336864411 325725642 383649176 844090894))))

lemma case27_ok : check case27 ⟨0,268435456,161061273,214748365,0,268435456,201326592,402653184⟩ = true := by decide +kernel


def case28 : Cover := (.cutP (.cutA (.leaf 436799462 214208502 313825825 1142569860)
(.leaf 493719270 244107063 312609148 1136163457))
(.leaf 466532299 247272104 328647425 1060961235))

lemma case28_ok : check case28 ⟨0,268435456,107374182,214748365,268435456,536870912,0,201326592⟩ = true := by decide +kernel


def case29 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 347424399 241171781 349039375 1009282963)
(.leaf 328056291 238368452 337799305 957630849))
(.cutP (.cutA (.leaf 297102354 256724576 376379092 941896436)
(.leaf 320637380 276185484 374302284 935737098))
(.leaf 314574383 282136045 390866447 910310889)))
(.cutK (.cutP (.leaf 353386982 241948508 350094265 1010329236)
(.leaf 333645184 239168383 338874675 958716648))
(.cutP (.cutA (.leaf 299818907 257208992 377054206 942572312)
(.leaf 326158654 277195572 375803064 936959457))
(.cutA (.leaf 283077564 255774077 365931747 893098846)
(.leaf 307176442 274685639 363844941 887333993)))))
(.cutJ (.cutK (.leaf 407401676 286823020 360197419 998967988)
(.cutP (.cutA (.leaf 343259349 294337683 372583228 930404492)
(.leaf 364863825 310479889 368660914 925741721))
(.leaf 355221907 315328514 382534422 896128852)))
(.cutK (.leaf 419256914 288520507 362848612 1000712358)
(.cutP (.cutA (.leaf 351271641 292732473 365111791 932075019)
(.leaf 375233727 306699843 354048402 927784222))
(.leaf 365846691 317607955 385837923 898495375)))))

lemma case29_ok : check case29 ⟨0,268435456,107374182,161061273,268435456,536870912,201326592,402653184⟩ = true := by decide +kernel


def case30 : Cover := (.cutA (.cutJ (.cutK (.leaf 320350002 248625382 340995321 906145334)
(.leaf 307670452 296185313 396288332 861069462))
(.cutK (.cutP (.leaf 314120450 236229379 327430189 907273462)
(.leaf 294834279 233116150 315744432 856020251))
(.cutP (.leaf 302229586 281381907 380895994 862560792)
(.leaf 284854215 279430050 369250777 813729263))))
(.cutJ (.cutK (.leaf 359074412 277420245 334124421 895357409)
(.leaf 347006940 328120102 387037549 846560512))
(.cutK (.leaf 369473271 279195067 336724421 897243266)
(.leaf 356970761 330503983 390393992 849014464))))

lemma case30_ok : check case30 ⟨0,268435456,161061273,214748365,268435456,536870912,201326592,402653184⟩ = true := by decide +kernel


def case31 : Cover := (.cutK (.leaf 611923157 332613978 372188738 1148719053)
(.cutP (.cutA (.cutJ (.cutK (.leaf 414051989 310519406 348442958 986472558)
(.leaf 399922711 360651476 398589664 929541522))
(.cutK (.leaf 432655493 313182275 353032497 988742749)
(.leaf 417725880 364220775 404308132 932489932)))
(.leaf 499292564 392150812 400387807 997282746))
(.cutA (.leaf 408246102 352746175 375081393 903079704)
(.leaf 437481548 375410562 367034626 894210302))))

lemma case31_ok : check case31 ⟨268435456,536870912,107374182,214748365,0,268435456,0,402653184⟩ = true := by decide +kernel


def case32 : Cover := (.cutK (.leaf 660468384 338051488 381788120 1152856248)
(.cutP (.cutA (.cutJ (.cutK (.leaf 450621331 315832093 357522394 990994467)
(.cutP (.leaf 417945410 350407483 390716526 935406974)
(.leaf 392094420 343960289 375870639 885321695)))
(.cutK (.leaf 467667029 316931413 357230146 993227976)
(.cutP (.leaf 433573784 347216624 376242670 938293233)
(.leaf 407299502 344191709 371588982 888318726))))
(.cutJ (.cutK (.leaf 490028503 341547930 355647998 984643725)
(.cutP (.leaf 455103491 375933995 382067529 927043479)
(.leaf 425548145 368874727 370300044 876808456)))
(.cutK (.leaf 510835374 338302932 341760881 987232576)
(.leaf 494876207 392684572 392500107 930353090))))
(.cutA (.cutJ (.cutK (.leaf 393842155 302235168 328415252 887052225)
(.leaf 382305603 355275755 379362237 835530301))
(.cutK (.leaf 409051703 304955272 332584090 889475071)
(.leaf 396991808 358902093 384638826 838644870)))
(.cutJ (.leaf 459275375 380304552 374357614 897737236)
(.cutK (.leaf 444716274 327472418 329231350 883278320)
(.leaf 433075167 383463765 379924637 830446311))))))

lemma case32_ok : check case32 ⟨268435456,536870912,107374182,214748365,268435456,536870912,0,402653184⟩ = true := by decide +kernel


def case33 : Cover := (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 311990038 258969360 421923925 1067302194)
(.leaf 323286946 271055440 421805611 1063534224))
(.leaf 317948085 272887659 429717846 1051542375))
(.cutP (.cutA (.leaf 304117937 277990186 447407379 1040566575)
(.leaf 315491377 290743539 447262153 1036261008))
(.leaf 310592278 292985830 456058594 1025575240)))
(.cutK (.cutP (.cutA (.leaf 312759812 259085586 422096556 1067469523)
(.leaf 324856460 271194378 421822911 1063851865))
(.leaf 319484600 273135943 430074397 1051888236))
(.cutP (.cutA (.leaf 304860233 278120954 447599373 1040752893)
(.leaf 317007048 290903801 447303748 1036613961))
(.leaf 312078023 293264931 456455174 1025959943))))
(.cutJ (.cutK (.cutP (.leaf 347657684 296635634 433741187 1068291510)
(.leaf 338980006 295619922 428051575 1043556051))
(.cutP (.leaf 340093284 317722368 459937181 1040819107)
(.leaf 331784542 316902575 454192368 1016517642)))
(.cutK (.cutP (.leaf 350927867 296939665 433831070 1068905984)
(.leaf 342171614 296146235 428889477 1044180200))
(.cutP (.leaf 343261828 318072698 460078642 1041500268)
(.leaf 334878668 317493065 455113837 1017209150)))))

lemma case33_ok : check case33 ⟨0,134217728,0,26843545,0,134217728,402653184,503316480⟩ = true := by decide +kernel


def case34 : Cover := (.cutA (.cutJ (.cutK (.leaf 315049757 279268673 432954251 1026983725)
(.leaf 307807498 300183562 459790774 1001474778))
(.cutK (.leaf 316549317 279523368 433316661 1027334947)
(.leaf 309258189 300469524 460193580 1001865200)))
(.cutJ (.cutK (.leaf 336052889 301813330 431141372 1018894006)
(.leaf 328978424 323881137 457732053 992303327))
(.cutK (.leaf 339163169 302351781 431986187 1019528074)
(.leaf 331995226 324484552 458660959 993005414))))

lemma case34_ok : check case34 ⟨0,134217728,26843545,53687091,0,134217728,402653184,503316480⟩ = true := by decide +kernel


def case35 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 315487337 322013575 497971553 1024208838)
(.leaf 308768043 344766240 526621996 999509306))
(.cutK (.leaf 316975746 322323288 498407262 1024626060)
(.leaf 310211162 345106510 527096311 999964159)))
(.cutJ (.cutK (.leaf 338591220 348178451 496957621 1014161027)
(.leaf 332000175 372153798 525455393 988322659))
(.cutK (.cutP (.leaf 336230157 340338409 487229674 1014907744)
(.leaf 328197187 339988703 482245765 991065604))
(.leaf 335020916 372872269 526546405 989133580))))
(.cutA (.leaf 310354130 345953022 516727394 987269416)
(.leaf 334195624 372343789 514776062 976320749)))

lemma case35_ok : check case35 ⟨0,134217728,0,53687091,0,134217728,503316480,603979776⟩ = true := by decide +kernel


def case36 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 313529073 259201789 422269147 1067636813)
(.leaf 326404005 270927171 420396506 1064169336))
(.leaf 321018895 273384125 430430774 1052233933))
(.cutP (.cutA (.leaf 305602067 278251693 447791316 1040939163)
(.leaf 318500977 290623774 445839726 1036966705))
(.leaf 313561752 293543903 456851538 1026344443)))
(.cutK (.cutP (.cutA (.leaf 314297816 259317969 422441695 1067804066)
(.leaf 327949210 270662781 418977726 1064486638))
(.cutA (.leaf 306497452 258950431 417301309 1043195596)
(.leaf 319644366 270335111 414703904 1039832065)))
(.cutP (.cutA (.leaf 306343434 278382402 447983208 1041125386)
(.leaf 319992778 290346772 444383356 1037319239))
(.leaf 315043434 293822746 457247686 1026728740))))

lemma case36_ok : check case36 ⟨0,67108864,0,26843545,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case37 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 339059354 282103222 417908036 1060958903)
(.leaf 351499854 292940165 415511780 1057977754))
(.leaf 345297085 296026904 427519300 1044803576))
(.cutP (.leaf 346343863 317493346 457116753 1042180509)
(.leaf 337907565 317385787 453732613 1017899706)))
(.cutK (.cutP (.cutA (.leaf 341386087 281447798 414936826 1061411342)
(.leaf 354610788 291885423 411025254 1058552329))
(.leaf 348374680 295486594 424701640 1045426179))
(.cutP (.leaf 349415330 316926369 454184877 1042859834)
(.leaf 340889466 316823463 450840976 1018589313))))

lemma case37_ok : check case37 ⟨67108864,134217728,0,26843545,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case38 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 313217477 272935773 425232502 1027685996)
(.leaf 305482090 272476045 419994488 1003217664))
(.leaf 310706816 300755348 460596161 1002255409))
(.cutK (.cutP (.leaf 314704663 273187021 425591534 1028036875)
(.leaf 306925165 272730547 420356416 1003574015))
(.leaf 312153350 301041033 460998516 1002645407)))
(.cutJ (.cutK (.leaf 342262684 302889737 432828813 1020161337)
(.leaf 335002163 325087340 459587479 993706514))
(.cutK (.leaf 345333192 303205822 432935248 1020793800)
(.leaf 337981006 325450363 459746275 994406630))))

lemma case38_ok : check case38 ⟨0,134217728,26843545,53687091,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case39 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 313893558 314804515 489341104 1025043048)
(.leaf 306723424 314852035 484192125 1001322867))
(.leaf 311652369 345446586 527570321 1000418733))
(.cutK (.cutP (.leaf 315370235 315110539 489773362 1025459800)
(.leaf 308158730 315161721 484627744 1001745499))
(.leaf 313091636 345786467 528044025 1000873029)))
(.cutJ (.cutK (.cutP (.leaf 339219061 339733299 484194520 1015653355)
(.leaf 331136912 339891631 480853882 991822077))
(.leaf 337994157 373032700 525934528 989943195))
(.cutK (.cutP (.leaf 342198204 339141378 481189421 1016397864)
(.leaf 334030445 339304261 477889665 992577409))
(.leaf 340900562 372367383 522793088 990751509))))
(.cutA (.leaf 313234238 346648769 517690067 988192006)
(.leaf 340184824 373805356 516953505 977964050)))

lemma case39_ok : check case39 ⟨0,134217728,0,53687091,134217728,268435456,503316480,603979776⟩ = true := by decide +kernel


def case40 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 375473775 326152313 442279575 1061516159)
(.leaf 367777206 348892788 468879987 1033159011))
(.cutK (.cutP (.leaf 373650677 318617004 431380019 1062354576)
(.leaf 363996968 317900094 428122159 1037549628))
(.cutP (.leaf 366067354 340817321 457473959 1034085245)
(.leaf 356801225 340327374 454229200 1009707232))))
(.cutJ (.cutK (.leaf 396458876 347388841 442175132 1055630993)
(.leaf 388869465 371095992 468709995 1026525016))
(.cutK (.cutP (.leaf 395520536 339104047 429270918 1056655181)
(.leaf 384921337 338012948 426186075 1031784447))
(.leaf 395676633 372383538 470976116 1027653120))))
(.cutA (.cutJ (.leaf 366104039 346120607 456021934 1020177242)
(.cutK (.leaf 360864610 323841215 431000937 1012816431)
(.leaf 353803887 347017795 457510105 985414774)))
(.leaf 392697265 368261767 456738698 1014639762)))

lemma case40_ok : check case40 ⟨134217728,268435456,0,53687091,0,134217728,402653184,503316480⟩ = true := by decide +kernel


def case41 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 360716320 372777976 496379028 1005586883)
(.leaf 354234336 397820337 524767634 978808858))
(.cutK (.leaf 365547053 373805898 498065441 1006598868)
(.leaf 358938910 398945575 526577523 979904253)))
(.cutJ (.cutK (.leaf 381906615 395933798 496137219 998182771)
(.leaf 375515628 421909584 524448012 970616640))
(.cutK (.leaf 388539563 397354905 498574243 999411753)
(.leaf 381986089 423462386 527051964 971943165))))
(.cutA (.leaf 357004834 396946427 513288895 967006854)
(.leaf 378827194 419923894 512155832 958984914)))

lemma case41_ok : check case41 ⟨134217728,268435456,0,53687091,0,134217728,503316480,603979776⟩ = true := by decide +kernel


def case42 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 378442276 317203538 425343675 1063191150)
(.leaf 368643698 316494117 422162290 1038399741))
(.cutP (.leaf 370714541 339330263 451250526 1035009224)
(.leaf 361309439 338847558 448083651 1010645693)))
(.cutK (.cutP (.leaf 383205097 315839270 419434207 1064025888)
(.leaf 373263278 315137222 416327439 1039247959))
(.cutP (.leaf 375335132 337895637 445155168 1035930958)
(.leaf 365792524 337420062 442064299 1011581840))))
(.cutJ (.cutK (.cutP (.leaf 401913780 336791806 420166760 1057675928)
(.leaf 391117838 335712007 417195580 1032822264))
(.cutP (.leaf 394214062 359818560 445838746 1028777037)
(.leaf 383826608 358942337 442855543 1004345579)))
(.cutK (.cutP (.leaf 408251873 334591999 411348775 1058693253)
(.leaf 397262434 333523129 408486954 1033856563))
(.cutP (.leaf 400371727 357503880 436726240 1029896794)
(.leaf 389797948 356638399 433855003 1005483504)))))

lemma case42_ok : check case42 ⟨134217728,268435456,0,26843545,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case43 : Cover := (.cutA (.cutJ (.cutK (.leaf 365643416 324684714 432408101 1013680430)
(.leaf 358450511 347961091 459046068 986368050))
(.cutK (.leaf 370136359 323247967 426494413 1014542473)
(.leaf 362813229 346448638 452949521 987318941)))
(.cutJ (.cutK (.leaf 388069792 344308471 429364823 1008039121)
(.leaf 380932992 368470384 455785235 979998498))
(.cutK (.leaf 394035172 341989439 420502781 1009090837)
(.leaf 386733753 366028808 446633952 981155018))))

lemma case43_ok : check case43 ⟨134217728,268435456,26843545,53687091,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case44 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 363627359 362577136 478057236 1007608155)
(.leaf 354592211 362336359 474905623 983687627))
(.leaf 363399147 397772236 521552934 980996480))
(.cutK (.cutP (.leaf 368115908 361066695 471779005 1008614758)
(.leaf 358948875 360832844 468704811 984709412))
(.leaf 367779987 396080182 514939682 982085557)))
(.cutJ (.cutK (.leaf 394626483 394910517 489439388 1000635750)
(.leaf 387914570 420893429 517662248 973263864))
(.cutK (.cutP (.leaf 393141483 381513503 463004490 1001854798)
(.leaf 382959391 380864853 460122348 977880714))
(.leaf 393760629 418165847 507706607 974578781))))
(.cutA (.cutJ (.leaf 361649427 398086585 515075327 968117180)
(.cutK (.leaf 356108784 370813715 480308672 960903949)
(.leaf 349966344 396352741 508562881 935303148)))
(.cutJ (.leaf 385044567 420327901 511384027 960328944)
(.cutK (.leaf 380047931 391209903 473661684 954005232)
(.leaf 373922829 417537681 501578097 927650653)))))

lemma case44_ok : check case44 ⟨134217728,268435456,0,53687091,134217728,268435456,503316480,603979776⟩ = true := by decide +kernel


def case45 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 309309886 300208195 449601616 988778396)
(.leaf 331059377 323022763 446966756 979819787))
(.leaf 324204071 329616516 466598283 958592898))
(.cutP (.leaf 327287659 380108254 537445504 960005554)
(.leaf 313005894 380735174 526723931 913738278)))
(.cutK (.cutP (.cutA (.cutJ (.leaf 310758510 300501332 450010846 989174900)
(.cutK (.leaf 303827722 279266082 423446959 979194675)
(.leaf 297167549 300794319 450419840 954764480)))
(.leaf 337039782 324253286 448819851 981244301))
(.cutA (.leaf 296805381 300534139 439672122 941406634)
(.leaf 319662150 322766234 436968213 932865433)))
(.cutP (.leaf 333051915 381663146 539495544 961959018)
(.leaf 318460065 382326323 528809887 915745105))))

lemma case45_ok : check case45 ⟨0,134217728,53687091,107374182,0,268435456,402653184,603979776⟩ = true := by decide +kernel


def case46 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 351761488 344282505 444634015 972156317)
(.leaf 371475683 364128151 442538868 965524907))
(.leaf 361341792 368387280 455650125 939095383))
(.cutP (.leaf 368558794 424980220 526827073 936567208)
(.leaf 350726052 422585491 513364414 889823308)))
(.cutK (.cutP (.cutA (.leaf 360959543 346200141 447670001 974093555)
(.leaf 383976305 366762932 446859471 967884734))
(.cutA (.leaf 341553969 343421552 434642142 925541047)
(.leaf 362511497 362650226 432606888 919189444)))
(.cutP (.leaf 380665155 428273831 531715558 939691280)
(.leaf 362141005 425931978 518225765 893040091))))

lemma case46_ok : check case46 ⟨134217728,268435456,53687091,107374182,0,268435456,402653184,603979776⟩ = true := by decide +kernel


def case47 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 343424992 431296942 621816501 1006598768)
(.leaf 330041361 433086521 611532637 961327473))
(.leaf 342299259 512017478 714258875 962567332))
(.cutK (.cutP (.cutA (.leaf 314174575 395068800 588237614 986896456)
(.leaf 343151844 425543706 586999885 974677791))
(.leaf 335834624 434866172 613866125 963531184))
(.leaf 348164682 514023885 716870869 965005558)))
(.cutJ (.cutK (.cutP (.leaf 392507312 486123339 615886607 979599443)
(.leaf 375373276 484535533 602148113 933834345))
(.leaf 395141888 571710300 708832625 930918206))
(.cutK (.cutP (.cutA (.leaf 371183846 452724709 582969699 964284823)
(.leaf 398294826 478036314 579557218 955331890))
(.leaf 387662340 488307025 607727297 937300689))
(.cutP (.leaf 394179475 549600462 683630693 934689815)
(.leaf 377690763 550428484 673558180 890928768)))))

lemma case47_ok : check case47 ⟨0,268435456,0,53687091,0,268435456,603979776,805306368⟩ = true := by decide +kernel


def case48 : Cover := (.cutA (.cutJ (.leaf 344073147 519434730 693843544 937275140)
(.cutK (.leaf 332029134 458980670 627175197 918831668)
(.leaf 322307140 521510909 696538898 879028309)))
(.cutJ (.leaf 392546460 571628617 680651832 905080585)
(.cutK (.leaf 383118257 510169786 619060162 892140518)
(.leaf 373593302 575682171 686568713 847773038))))

lemma case48_ok : check case48 ⟨0,268435456,53687091,107374182,0,268435456,603979776,805306368⟩ = true := by decide +kernel


def case49 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 315066037 259434125 422614203 1067971280)
(.leaf 329492042 270401180 417566521 1064803770))
(.cutA (.leaf 307243073 259068077 417475124 1043365404)
(.leaf 321141369 270076355 413315015 1040154166)))
(.cutP (.cutA (.leaf 307084329 278513081 448175049 1041311562)
(.leaf 321482419 290072763 442934587 1037671564))
(.leaf 316523038 294101461 457643620 1027112835)))
(.cutK (.cutP (.cutA (.leaf 315833732 259550258 422786668 1068138455)
(.leaf 331032470 270142340 416162839 1065120733))
(.cutA (.leaf 307988196 259185700 417648896 1043535172)
(.leaf 322636100 269820352 411933518 1040476089)))
(.cutP (.cutA (.leaf 307824749 278643730 448366839 1041497690)
(.leaf 322969872 289801718 441493370 1038023679))
(.cutA (.leaf 300344124 278509810 443228584 1017340526)
(.leaf 314951053 289718415 437282735 1013820313)))))

lemma case49_ok : check case49 ⟨0,67108864,0,26843545,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case50 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 343707022 280804125 411997678 1061863372)
(.leaf 357710713 290857429 406611218 1059126135))
(.leaf 351441182 294957627 421913074 1046048012))
(.cutP (.cutA (.leaf 335670013 301016064 437150817 1034298078)
(.leaf 349646628 311576913 431556932 1031162413))
(.leaf 343861163 316273254 447978509 1019277973)))
(.cutK (.cutP (.cutA (.leaf 346022059 280171974 409090159 1062314992)
(.leaf 360799416 289855425 402268214 1059699175))
(.leaf 354496389 294439781 419153228 1046669077))
(.cutP (.cutA (.leaf 337907931 300346795 434150127 1034798741)
(.leaf 352635584 310514634 427066311 1031796436))
(.leaf 346822471 315734921 445144842 1019965691))))

lemma case50_ok : check case50 ⟨67108864,134217728,0,26843545,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case51 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 316189682 273438165 425950388 1028387582)
(.leaf 308366191 272984940 420718162 1003930186))
(.cutP (.leaf 308994798 293899175 452454195 1003035194)
(.leaf 301533023 293691716 447225664 979051497)))
(.cutK (.cutP (.leaf 317672505 273689205 426309063 1028738118)
(.leaf 309805138 273239224 421079725 1004286179))
(.cutP (.leaf 310429808 294181228 452853043 1003424769)
(.leaf 302926292 293977326 447627715 979446873))))
(.cutJ (.cutK (.leaf 348320448 302643319 430122077 1021425463)
(.leaf 340877464 324864175 456860073 995105765))
(.cutK (.cutP (.leaf 345491101 294081467 415758844 1022056330)
(.leaf 336574104 293706174 412275763 997521763))
(.leaf 343763470 324290467 454002654 995803923))))

lemma case51_ok : check case51 ⟨0,134217728,26843545,53687091,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case52 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 316844918 315416409 490205367 1025876318)
(.leaf 309592138 315471247 485063103 1002167887))
(.leaf 314528939 346126155 528517424 1001327045))
(.cutK (.cutP (.leaf 318317576 315722125 490637119 1026292602)
(.leaf 311023619 315780613 485498203 1002590030))
(.leaf 315964253 346465649 528990520 1001780784)))
(.cutJ (.cutK (.cutP (.leaf 345167404 338562385 478214007 1017141274)
(.leaf 336914538 338729806 474954662 993331604))
(.leaf 343797165 371716491 519681762 991558527))
(.cutK (.cutP (.cutA (.leaf 330456022 321637289 460116699 1008102236)
(.leaf 345138743 332284081 452771712 1004695255))
(.leaf 339789025 338168011 472048511 994084667))
(.leaf 346683815 371079746 516600186 992364252))))
(.cutA (.leaf 316106144 347343685 518651465 989113430)
(.cutJ (.leaf 343054657 372886507 513099717 978783682)
(.cutK (.leaf 336864057 347665164 481583791 970387500)
(.leaf 330538774 372231866 510071396 945808380)))))

lemma case52_ok : check case52 ⟨0,134217728,0,53687091,268435456,402653184,503316480,603979776⟩ = true := by decide +kernel


def case53 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 316600895 259666369 422959093 1068305593)
(.leaf 332570459 269886233 414766629 1065437528))
(.cutA (.leaf 308732818 259303298 417822627 1043704899)
(.leaf 324128531 269567072 410559365 1040797837)))
(.cutP (.cutA (.leaf 308564689 278774350 448558577 1041683771)
(.leaf 324455107 289533605 440059654 1038375586))
(.cutA (.leaf 301062617 278642068 443421773 1017529379)
(.leaf 316392834 289453099 435871335 1014177518))))
(.cutK (.cutP (.cutA (.leaf 317367523 259782456 423131477 1068472693)
(.leaf 334105981 269632831 413377843 1065754153))
(.cutA (.leaf 309476933 259420873 417996315 1043874587)
(.leaf 325618631 269316489 409192507 1041119410)))
(.cutP (.cutA (.leaf 309304146 278904940 448750265 1041869805)
(.leaf 325938095 289268396 438633390 1038727284))
(.cutA (.leaf 301780651 278774296 443614911 1017718183)
(.leaf 317832490 289190679 434467259 1014534506)))))

lemma case53_ok : check case53 ⟨0,67108864,0,26843545,402653184,536870912,402653184,503316480⟩ = true := by decide +kernel


def case54 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 348331103 279551123 406213847 1062766203)
(.leaf 363876698 288878680 397994821 1060271450))
(.cutA (.leaf 339302868 279072248 402218772 1038091554)
(.leaf 354256083 288234883 394199499 1035565398)))
(.cutP (.cutA (.leaf 340140372 299689653 431180972 1035298901)
(.leaf 355614072 309479424 422646200 1032429522))
(.leaf 349773216 315208234 442339615 1020652467)))
(.cutK (.cutP (.cutA (.leaf 350634061 278941354 403368321 1063217007)
(.leaf 366942366 287926485 393789647 1060842962))
(.cutA (.leaf 341537297 278466857 399414255 1038549475)
(.leaf 357230119 287288827 390053208 1036146043)))
(.cutP (.cutA (.leaf 342367253 299044405 428242938 1035798560)
(.leaf 358581916 308470529 418295213 1033061671))
(.cutA (.leaf 333666004 298798515 424296718 1011569131)
(.leaf 349278110 308051118 414555560 1008799555)))))

lemma case54_ok : check case54 ⟨67108864,134217728,0,26843545,402653184,536870912,402653184,503316480⟩ = true := by decide +kernel


def case55 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 319153101 273940140 426667561 1029088484)
(.leaf 311241977 273493400 421441107 1004641993))
(.cutP (.leaf 311862790 294463149 453251672 1003814134)
(.leaf 304317639 294262797 448029542 979842029)))
(.cutK (.cutP (.leaf 320631442 274190971 427025881 1029438680)
(.leaf 312676681 273747468 421802307 1004997628))
(.cutP (.leaf 313293719 294744935 453650082 1004203288)
(.leaf 305707037 294548131 448431144 980236965))))
(.cutJ (.cutK (.cutP (.leaf 348444569 293579428 413066257 1022686401)
(.leaf 339438797 293209269 409622761 998161846))
(.cutP (.leaf 341069303 315108613 439027383 996501106)
(.leaf 332453508 314998013 435627450 972442316)))
(.cutK (.cutP (.leaf 351387003 293088058 410401209 1023315680)
(.leaf 342293064 292723012 406996841 998801107))
(.cutP (.leaf 343923529 314598158 436289307 997197317)
(.leaf 335223438 314492606 432929116 973149123)))))

lemma case55_ok : check case55 ⟨0,134217728,26843545,53687091,402653184,536870912,402653184,503316480⟩ = true := by decide +kernel


def case56 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 319788184 316027687 491068618 1026708652)
(.leaf 312453148 316089820 485933045 1003011930))
(.leaf 317397553 346804951 529463312 1002234246))
(.cutK (.cutP (.cutA (.leaf 301894305 299148108 475274475 1016131071)
(.leaf 318434564 310020045 464796044 1012540046))
(.leaf 313880699 316398867 486367629 1003433587))
(.leaf 316222445 344425776 526147374 999054172)))
(.cutJ (.cutK (.cutP (.cutA (.leaf 332617555 320940654 457055961 1008650502)
(.leaf 348025591 331185902 448206696 1005387869))
(.leaf 342653746 337618633 469170855 994836601))
(.cutP (.leaf 344196334 360726298 500039846 993168691)
(.leaf 336121839 361184401 496908778 969844432)))
(.cutK (.cutP (.cutA (.leaf 334773979 320256755 454026638 1009198165)
(.leaf 350902632 330115859 443711610 1006079362))
(.leaf 345508550 337081430 466321341 995587409))
(.leaf 346914847 364161677 503803461 987510427))))

lemma case56_ok : check case56 ⟨0,134217728,0,26843545,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case57 : Cover := (.cutA (.leaf 318969653 348037772 519611593 990033694)
(.cutJ (.cutK (.leaf 339657192 347078627 478683388 971150347)
(.leaf 333255944 371617431 507101344 946635219))
(.cutK (.leaf 342440377 346504873 475811084 971912030)
(.leaf 330728961 365503085 497633988 941152561))))

lemma case57_ok : check case57 ⟨0,134217728,26843545,53687091,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case58 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 387938553 314522365 413648311 1064858799)
(.leaf 377855142 313827581 410614350 1040094292))
(.cutP (.leaf 379928588 336511498 439184602 1036850459)
(.leaf 370249965 336042947 436167913 1012515685)))
(.cutK (.cutP (.leaf 392642107 313251071 407982781 1065689890)
(.leaf 382418776 312563449 405019866 1040938747))
(.cutP (.cutA (.leaf 367146059 320324633 420223192 1028993956)
(.leaf 381434017 329794855 413604543 1026371517))
(.leaf 374681288 334714364 430391356 1013447239))))
(.cutJ (.cutK (.cutP (.leaf 414533740 332498587 402805839 1059707178)
(.leaf 403354082 331440307 400049252 1034887366))
(.cutP (.leaf 406477204 355302320 427892181 1031012418)
(.leaf 395720086 354447230 425128729 1006617184)))
(.cutK (.leaf 428753703 339637325 409222706 1060717722)
(.cutP (.leaf 412529625 353207923 419325988 1032123936)
(.leaf 401592186 352362903 416666313 1007746645)))))

lemma case58_ok : check case58 ⟨134217728,268435456,0,26843545,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case59 : Cover := (.cutA (.cutJ (.cutK (.leaf 374601634 321860867 420702907 1015402570)
(.leaf 367150316 344989056 446976228 988267457))
(.cutK (.leaf 379038790 320521586 415030443 1016260728)
(.leaf 371461361 343580413 441123073 989213609)))
(.cutJ (.cutK (.leaf 399948080 339781894 411913322 1010138954)
(.leaf 392485700 363705611 437758265 982307173))
(.cutK (.leaf 405807760 337679958 403586040 1011183497)
(.leaf 398188136 361494600 429147823 983454994))))

lemma case59_ok : check case59 ⟨134217728,268435456,26843545,53687091,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case60 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 372579259 359609940 465626629 1009618690)
(.leaf 363281694 359382907 462628009 985728448))
(.cutP (.leaf 365832144 383834151 492969143 983171500)
(.leaf 356892750 383862725 489989158 959739340)))
(.cutK (.cutP (.leaf 377016958 358204910 459596950 1010619966)
(.leaf 367590233 357984596 456672106 986744748))
(.cutP (.leaf 370150830 382354582 486762091 984254327)
(.leaf 361087490 382389727 483857279 960837771))))
(.cutJ (.cutK (.cutP (.leaf 399082441 379196506 453883351 1003068932)
(.leaf 388723833 378558150 451111583 979113882))
(.cutP (.leaf 392292645 404193403 480775713 975887962)
(.leaf 382309276 403784112 477993995 952387594)))
(.cutK (.cutP (.leaf 404973942 376993195 445033148 1004278186)
(.leaf 394441579 376364793 442367693 980342043))
(.cutP (.leaf 398034103 401874503 471646214 977191450)
(.leaf 387883441 401475178 468973381 953710747)))))

lemma case60_ok : check case60 ⟨134217728,268435456,0,26843545,268435456,402653184,503316480,603979776⟩ = true := by decide +kernel


def case61 : Cover := (.cutA (.cutJ (.cutK (.leaf 360327124 369276507 474157021 961938388)
(.leaf 354074806 394733208 502236914 936420738))
(.cutK (.leaf 364521231 367793408 468126449 962970010)
(.leaf 358160616 393170981 496032820 937535034)))
(.cutJ (.cutK (.leaf 385650249 388764285 464504775 955257826)
(.leaf 379386233 414963606 492145957 928999797))
(.cutK (.leaf 391206317 386437493 455615812 956505280)
(.leaf 384806250 412515000 482984108 930342957))))

lemma case61_ok : check case61 ⟨134217728,268435456,26843545,53687091,268435456,402653184,503316480,603979776⟩ = true := by decide +kernel


def case62 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 397315272 312023720 402434507 1066519168)
(.leaf 386953706 311343162 399540921 1041781332))
(.cutP (.cutA (.leaf 370866694 318923169 414431418 1029746528)
(.leaf 385890485 328039521 406515677 1027231743))
(.leaf 379086060 333432547 424731585 1014376511)))
(.cutK (.cutP (.leaf 401957604 310838718 397000469 1067346642)
(.leaf 391459505 310165132 394174544 1042622056))
(.cutP (.cutA (.leaf 374569665 317567290 408759456 1030497591)
(.leaf 390320216 326353347 399608502 1028089745))
(.leaf 383463886 332195811 419185644 1015303513))))
(.cutJ (.cutK (.leaf 434920702 337616185 400944531 1061724905)
(.cutP (.cutA (.leaf 400679283 336845663 398880450 1024869292)
(.leaf 415228353 345357488 391509212 1022645249))
(.leaf 407413521 350379876 408457804 1008871917)))
(.cutK (.leaf 441026668 335690546 392916533 1062728747)
(.cutP (.cutA (.leaf 405825222 334845731 390818138 1025823635)
(.leaf 421078088 343060045 382366618 1023686515))
(.leaf 413183474 348492965 400493688 1009993026)))))

lemma case62_ok : check case62 ⟨134217728,268435456,0,26843545,402653184,536870912,402653184,503316480⟩ = true := by decide +kernel


def case63 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 376705348 310642884 396550409 1017116956)
(.leaf 366571205 309922134 393461477 992529595))
(.leaf 375745991 342220863 435387032 990157411))
(.cutK (.cutP (.leaf 381076696 309472225 391252979 1017971263)
(.leaf 370810235 308759256 388234304 993397825))
(.cutP (.leaf 373499769 331733437 416285501 991098871)
(.leaf 363649865 331256186 413288419 966985802))))
(.cutJ (.cutK (.leaf 411613567 335678136 395510986 1012224486)
(.leaf 403840467 359389981 420792730 984598510))
(.cutK (.leaf 417364972 333771288 387678650 1013261943)
(.cutP (.leaf 402034868 347650547 397926689 985737748)
(.leaf 391027266 346790761 395254737 961572995)))))

lemma case63_ok : check case63 ⟨134217728,268435456,26843545,53687091,402653184,536870912,402653184,503316480⟩ = true := by decide +kernel


def case64 : Cover := (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 363214511 341056984 439686418 1002341111)
(.leaf 378176359 350574549 431473329 999488798))
(.leaf 371874096 356636046 450834079 987758327))
(.cutP (.leaf 374445211 380927914 480675624 985334055)
(.leaf 365259192 380969532 477844218 961933016)))
(.cutK (.cutP (.cutA (.leaf 366807865 339619891 433819102 1003161114)
(.leaf 382240074 348555430 424094106 1000197419))
(.leaf 376132919 355335475 445110994 988769199))
(.cutP (.leaf 370145595 370835404 465824498 977710277)
(.leaf 361135799 371100507 463261166 954496322))))
(.cutJ (.cutK (.cutP (.cutA (.leaf 392904769 359757604 423548212 996812266)
(.leaf 407394807 368623689 415893984 994295180))
(.leaf 400111960 374278946 433880778 981565233))
(.cutP (.leaf 403728629 399669720 462780346 978489288)
(.leaf 393413230 399280026 460212452 955028108)))
(.cutK (.cutP (.cutA (.leaf 396326265 356100789 413791251 996447341)
(.leaf 410121583 363315087 403948933 992952440))
(.leaf 403175794 369773116 423361644 980520270))
(.leaf 404745962 396464641 459803371 969284242))))

lemma case64_ok : check case64 ⟨134217728,268435456,0,26843545,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case65 : Cover := (.cutA (.cutJ (.cutK (.leaf 368690767 366362475 462213957 963998831)
(.leaf 362223466 391664017 489947623 938646053))
(.cutK (.leaf 372835418 364981845 456416628 965024863)
(.leaf 358222963 381837708 475361886 931403052)))
(.cutJ (.cutK (.leaf 396715590 384223439 446984956 957747630)
(.leaf 390182387 410185498 474082774 931680178))
(.cutK (.leaf 400057539 379997379 436663329 957093206)
(.leaf 384545556 396657736 455130205 923018143))))

lemma case65_ok : check case65 ⟨134217728,268435456,26843545,53687091,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case66 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 305232963 279527133 423814808 979556441)
(.leaf 298528800 301087156 450828599 955166007))
(.cutK (.leaf 306636090 279788065 424182466 979918018)
(.leaf 299888118 301379844 451237121 955567302)))
(.cutJ (.leaf 340014295 324867548 449743034 981955028)
(.cutK (.leaf 333285550 301509987 420158070 973069147)
(.leaf 326532517 324256844 446915539 947761694))))
(.cutA (.leaf 299524303 301135009 440503303 942223101)
(.leaf 325249676 324020905 438816774 934331152)))
(.cutP (.cutA (.leaf 301664777 348263704 508160033 942528032)
(.leaf 329525447 374812976 507245554 932798712))
(.leaf 323879693 383913348 530889950 917746285)))

lemma case66_ok : check case66 ⟨0,134217728,53687091,107374182,268435456,402653184,402653184,603979776⟩ = true := by decide +kernel


def case67 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 308037074 280048880 424549933 980279409)
(.leaf 301245481 301672383 451645409 955968368))
(.cutK (.leaf 309435892 280309578 424917210 980640613)
(.leaf 302600863 301964773 452053462 956369204)))
(.cutJ (.cutK (.leaf 336074125 300980572 417483138 973719487)
(.leaf 329239840 323705144 444168910 948480367))
(.cutK (.leaf 338852261 300462357 414835279 974368972)
(.leaf 331937522 323165408 441449408 949197995))))
(.cutA (.leaf 302235092 301735233 441333496 943038600)
(.leaf 330733389 324338790 437788580 935792503)))
(.cutP (.cutA (.leaf 304371921 348974149 509135700 943473815)
(.leaf 334931336 373584480 501430420 934478008))
(.leaf 329263780 385496281 532964171 919741863)))

lemma case67_ok : check case67 ⟨0,134217728,53687091,107374182,402653184,536870912,402653184,603979776⟩ = true := by decide +kernel


def case68 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 369754247 345218555 441853942 976020977)
(.leaf 395518053 363532465 433672786 970226597))
(.cutA (.leaf 350006276 344410837 434774718 927531949)
(.leaf 373646027 361938443 426964775 921611281)))
(.cutP (.cutA (.leaf 356270624 396262156 497459120 924454228)
(.leaf 381997757 416052405 488378191 917214963))
(.leaf 373382791 429259163 523032533 896230434)))
(.cutK (.cutP (.cutA (.cutJ (.leaf 373773031 341526024 429086450 976981037)
(.cutK (.leaf 367104984 316708308 397727547 968905509)
(.leaf 360120635 340136576 423509485 942968584)))
(.cutJ (.leaf 400673575 357954180 415071964 971390868)
(.cutK (.leaf 394274432 331769879 382012739 964100283)
(.leaf 387228707 355834708 407020590 937503056))))
(.cutA (.leaf 357993256 341692392 423758112 929512476)
(.leaf 384134442 357689511 410791044 924014325)))
(.cutP (.cutA (.leaf 364321328 393208349 485432395 926711155)
(.leaf 392607479 411292168 470663000 919932339))
(.cutA (.leaf 345644968 393577124 478778099 880272122)
(.leaf 371714440 410778494 464416009 873370680)))))

lemma case68_ok : check case68 ⟨134217728,268435456,53687091,107374182,268435456,536870912,402653184,603979776⟩ = true := by decide +kernel


def case69 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 317035016 395867107 589332960 987939663)
(.leaf 348922282 424088152 580457709 976515526))
(.leaf 341592126 436640904 616192576 965728485))
(.leaf 348707809 510004878 711638269 960121440))
(.cutK (.cutP (.cutA (.leaf 312486478 388566290 579310606 978397571)
(.leaf 343708896 410875963 560237906 965297939))
(.leaf 335884434 425832053 602014346 952341041))
(.leaf 333490623 488135570 683125777 933535110)))

lemma case69_ok : check case69 ⟨0,134217728,0,53687091,268435456,536870912,603979776,805306368⟩ = true := by decide +kernel


def case70 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.leaf 375261852 447733814 567179427 965513439)
(.leaf 377263810 443484236 557944383 964362950))
(.cutJ (.cutK (.leaf 393104901 442409316 526587967 949478390)
(.leaf 387167810 470362643 556010956 923846608))
(.cutK (.cutP (.leaf 391657236 427858698 499159215 950872357)
(.leaf 381865793 427699479 496477218 927860103))
(.leaf 387844620 462413184 541404905 920934782))))
(.cutA (.leaf 362211318 450532888 563067764 921194060)
(.leaf 389999586 472654530 552880135 912583671)))
(.cutP (.leaf 394489472 533906304 657435097 927109169)
(.leaf 378468003 538398426 656046233 883947291)))
(.cutK (.cutP (.cutA (.leaf 373746369 429912132 539908121 954228418)
(.cutJ (.leaf 398190795 447178685 520456319 944747913)
(.leaf 391622361 431936928 499706387 935282633)))
(.leaf 391982246 465513297 569542178 925623224))
(.leaf 394698898 533623150 658985533 906131794)))

lemma case70_ok : check case70 ⟨134217728,268435456,0,53687091,268435456,536870912,603979776,805306368⟩ = true := by decide +kernel


def case71 : Cover := (.cutA (.cutJ (.cutK (.leaf 337532901 460813157 629562062 921082000)
(.leaf 322280898 517351680 691138771 873931982))
(.leaf 333945192 494685467 661674530 907366421))
(.cutJ (.cutK (.cutP (.leaf 381589988 490626124 599430444 895667247)
(.leaf 363752381 489260033 585598602 851155242))
(.leaf 374820697 568709718 681170755 841425035))
(.leaf 392454629 543361666 654254156 880842375)))

lemma case71_ok : check case71 ⟨0,268435456,53687091,107374182,268435456,536870912,603979776,805306368⟩ = true := by decide +kernel


def case72 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 416587822 367513555 442293339 1050470827)
(.leaf 409089882 392080132 468783591 1020723099))
(.cutK (.leaf 425516161 369002884 445101589 1051651002)
(.leaf 417794348 393740241 471812180 1022019624)))
(.cutJ (.cutK (.leaf 435905974 386602947 442591788 1045909060)
(.leaf 428484838 411934914 469053461 1015605391))
(.cutK (.leaf 446757347 388179341 445377136 1047221582)
(.leaf 439077712 413700411 472073532 1017043965))))
(.cutA (.leaf 413449708 388205541 456143684 1008972326)
(.leaf 433340725 406997028 455733698 1003972390)))
(.cutP (.cutA (.cutJ (.cutK (.leaf 402208905 417759097 496161091 991723411)
(.leaf 395892172 444553413 524417277 963487068))
(.cutK (.leaf 410703435 419587984 499405299 993132300)
(.leaf 404190143 446548193 527871690 965004039)))
(.cutJ (.leaf 433374310 465871870 524617196 992163332)
(.cutK (.leaf 432020331 440309354 499647358 987597812)
(.leaf 425533857 468004564 528089525 958900730))))
(.cutA (.leaf 399711476 441423025 511298494 952002105)
(.leaf 419707500 461575538 510659561 945867790))))

lemma case72_ok : check case72 ⟨268435456,402653184,0,53687091,0,134217728,402653184,603979776⟩ = true := by decide +kernel


def case73 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 433495440 365549235 432585732 1052825674)
(.leaf 425555548 390108652 458889506 1023309484))
(.cutK (.leaf 441379057 362307419 420585999 1053994885)
(.cutP (.leaf 424534241 375865840 428800526 1024592735)
(.leaf 412921671 374599243 426123677 1000126556))))
(.cutJ (.cutK (.leaf 456278937 383700446 429772628 1048526122)
(.leaf 448348976 408997527 455954042 1018472914))
(.cutK (.leaf 465657395 379552353 414965649 1049822761)
(.cutP (.leaf 447839435 393085045 421305057 1019892343)
(.leaf 435186131 391410989 418803175 995382253)))))
(.cutA (.cutJ (.cutK (.leaf 409641763 362753525 426584315 1003083383)
(.leaf 402550045 387695389 452808904 974416788))
(.cutK (.leaf 417047235 359541712 414886888 1004293553)
(.leaf 409760131 384318284 440718985 975743895)))
(.cutJ (.leaf 443109898 405870186 450207967 1005429436)
(.cutK (.leaf 439196517 376005263 409591503 1000038588)
(.leaf 431916482 401430988 435144437 970954480)))))

lemma case73_ok : check case73 ⟨268435456,402653184,0,53687091,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case74 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 418260814 415769854 486083479 994533288)
(.leaf 411557326 442535991 514159708 966511815))
(.cutK (.cutP (.leaf 417284073 400612163 454759831 995926452)
(.leaf 406078251 399537341 452044767 971896162))
(.leaf 418846079 438772783 500979559 968010489)))
(.cutJ (.cutK (.leaf 441056908 435372722 483022464 989146197)
(.leaf 434350771 462825767 510970469 960563316))
(.cutK (.cutP (.leaf 440560668 418479404 446966262 990683354)
(.leaf 428328380 416972378 444399354 966606764))
(.leaf 443049250 458032989 494674828 962212893))))
(.cutA (.cutJ (.leaf 407489679 441065145 508024235 953538440)
(.leaf 414708995 437331010 495167679 955065451))
(.cutJ (.leaf 429024504 460436280 504933315 947564237)
(.leaf 437625192 455684405 489047909 949247387))))

lemma case74_ok : check case74 ⟨268435456,402653184,0,53687091,134217728,268435456,503316480,603979776⟩ = true := by decide +kernel


def case75 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 454458014 404728544 443038063 1041847011)
(.leaf 447100115 430743318 469483646 1011057189))
(.cutK (.leaf 467244304 406386351 445827123 1043272827)
(.leaf 459595646 432608356 472521539 1012616692)))
(.cutJ (.cutK (.leaf 472287210 421956803 443606963 1038206605)
(.leaf 464980092 448581711 470046338 1006988135))
(.cutK (.leaf 487010589 423689742 446420561 1039730163)
(.leaf 479382484 450539625 473122523 1008651417))))
(.cutA (.leaf 452417215 424727562 455473214 999528165)
(.leaf 470724721 441480191 455334891 995551569)))
(.cutP (.cutA (.cutJ (.leaf 452635519 485973743 525004027 986695985)
(.cutK (.leaf 452560074 459893745 500088774 982682403)
(.leaf 446088116 488237858 528519875 953489872)))
(.cutJ (.leaf 471096341 504957379 525544272 981821644)
(.cutK (.leaf 472357933 478427162 500693040 978287115)
(.leaf 465889291 507345208 529123269 948659220))))
(.cutA (.leaf 438864616 480499330 510196156 940435441)
(.leaf 457230742 498299870 509875581 935590546))))

lemma case75_ok : check case75 ⟨402653184,536870912,0,53687091,0,134217728,402653184,603979776⟩ = true := by decide +kernel


def case76 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 478268865 400858611 427175518 1044687823)
(.leaf 470340328 426812775 453247953 1014163193))
(.cutK (.leaf 489093082 395805222 409657372 1046092129)
(.cutP (.leaf 470309409 409254838 414183833 1015696864)
(.leaf 456618114 407170890 411841733 991150117))))
(.cutJ (.cutK (.leaf 499493518 417095039 424760442 1041239746)
(.cutP (.leaf 479985102 430266711 427321434 1010297962)
(.leaf 465638484 427741640 424865002 985689179)))
(.cutK (.leaf 511709581 411141631 404621391 1042735555)
(.cutP (.leaf 491969854 424459390 407392904 1011928037)
(.leaf 477247159 421966264 405198548 987350570)))))
(.cutA (.cutJ (.leaf 463750101 422865206 447686710 1001107121)
(.cutK (.leaf 460511178 391470562 404574057 996238167)
(.leaf 453231241 417468772 429864189 966684537)))
(.cutJ (.leaf 483581766 438867717 445328423 997235012)
(.cutK (.leaf 481021951 406019081 399801041 992822535)
(.leaf 473735508 432522781 424842123 962853152)))))

lemma case76_ok : check case76 ⟨402653184,536870912,0,53687091,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case77 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 463041542 453819571 480204658 984354588)
(.leaf 456322467 481875937 508038684 955281692))
(.cutK (.cutP (.leaf 462993735 435219765 439563701 986011699)
(.leaf 449737147 433278762 437130398 961896762))
(.cutP (.leaf 456264649 462215972 465840276 957056108)
(.leaf 443419052 460426248 463307689 933390142))))
(.cutJ (.cutK (.leaf 484244022 471201388 477590521 980064024)
(.leaf 477502539 499788262 505321827 950559706))
(.cutK (.cutP (.leaf 484609420 450926960 432505248 981821644)
(.leaf 470334726 448553593 430194228 957674836))
(.cutP (.leaf 477830985 478397590 458514857 952437995)
(.leaf 463980554 476151502 456077017 928739675)))))
(.cutA (.cutJ (.leaf 449690595 478564014 502064415 942266535)
(.leaf 459629871 472806516 483255865 944079870))
(.cutJ (.leaf 469529953 495557594 499381785 937535845)
(.leaf 480760212 488809325 477749738 939458522))))

lemma case77_ok : check case77 ⟨402653184,536870912,0,53687091,134217728,268435456,503316480,603979776⟩ = true := by decide +kernel


def case78 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 417524555 407761246 462018687 973509823)
(.leaf 394565235 401757112 446514215 924520098))
(.cutP (.leaf 405826319 463648043 518609522 919218041)
(.leaf 384370194 458143434 502295998 872158958)))
(.cutK (.cutP (.cutA (.leaf 406111169 386058450 446309256 962442152)
(.leaf 427391253 404192638 445961608 957631388))
(.leaf 412812756 406073393 453360688 927971665))
(.cutP (.cutA (.leaf 393217521 440400636 501438146 907746289)
(.leaf 414536374 459860380 500797130 901824901))
(.leaf 401919668 463296090 510191142 876168974))))
(.cutJ (.cutK (.cutP (.leaf 451075737 439508253 456544027 962402004)
(.leaf 424440364 430735930 438614783 913204688))
(.cutP (.leaf 439611356 497272898 511929462 905846458)
(.leaf 414542817 488681418 492763769 858565052)))
(.cutK (.cutP (.cutA (.leaf 447847459 421261301 445773412 953347819)
(.leaf 467408798 436820871 444246817 949508779))
(.leaf 448950433 436586411 448235937 917161835))
(.cutP (.cutA (.leaf 435014134 478088206 500341232 896571478)
(.leaf 454581305 494598908 498453836 891878247))
(.leaf 438192436 495625010 503759861 863126827)))))

lemma case78_ok : check case78 ⟨268435456,536870912,53687091,107374182,0,268435456,402653184,603979776⟩ = true := by decide +kernel


def case79 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 408972495 503782962 587372813 944170517)
(.leaf 431064539 526967506 588461143 936992421))
(.leaf 416679171 528983874 595907215 913667691))
(.leaf 443857372 623343101 707334541 907897642))
(.cutK (.cutP (.cutA (.cutJ (.leaf 416349728 499364875 572912071 945858721)
(.cutK (.leaf 412511158 466452632 529550966 940857039)
(.leaf 406683482 495219965 558990397 914475859)))
(.cutJ (.cutK (.leaf 428182357 491350626 539787577 932739429)
(.leaf 422507166 520935634 569460439 905687302))
(.cutK (.leaf 436681871 486326736 523017050 934495884)
(.leaf 430820516 515674805 552228171 907544873))))
(.cutA (.leaf 403238625 501108808 570260359 901640127)
(.leaf 426462357 522143391 567636618 894685125)))
(.cutP (.leaf 445902970 598060820 672558903 912459679)
(.leaf 425785790 599499143 670080210 868427259))))

lemma case79_ok : check case79 ⟨268435456,402653184,0,53687091,0,268435456,603979776,805306368⟩ = true := by decide +kernel


def case80 : Cover := (.cutK (.cutP (.cutA (.leaf 452306265 548765450 589796515 930652182)
(.cutJ (.leaf 458703119 565433598 584466099 922880399)
(.cutK (.leaf 459932204 537281538 558401531 919787641)
(.leaf 454445587 568219131 588513511 891689972))))
(.leaf 454419054 567738209 591594385 898225293))
(.cutP (.leaf 468949417 642039294 677746095 890372820)
(.leaf 445146600 633352621 654774099 846016246)))

lemma case80_ok : check case80 ⟨402653184,536870912,0,53687091,0,134217728,603979776,805306368⟩ = true := by decide +kernel


def case81 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 450136509 510973434 536740037 926962073)
(.leaf 444440502 541098454 566295842 899410957))
(.cutK (.leaf 459980669 504890791 516858772 928847463)
(.leaf 454075257 534738800 545858099 901400798)))
(.cutJ (.cutK (.leaf 471288856 529385515 533918931 921804730)
(.leaf 465561151 559978091 563369405 893816508))
(.cutK (.cutP (.leaf 471588445 506866617 485418180 923796652)
(.leaf 458139295 504753993 482843424 900563702))
(.leaf 476473540 552538648 539825295 895914879))))
(.cutA (.leaf 448793843 541768588 565274394 888528932)
(.leaf 470265493 560113835 563125333 883039951)))
(.cutP (.cutA (.leaf 462271987 608037366 633904724 880255154)
(.leaf 485655509 628293329 631735645 873958289))
(.leaf 469781962 639174250 661239530 851231604)))

lemma case81_ok : check case81 ⟨402653184,536870912,0,53687091,134217728,268435456,603979776,805306368⟩ = true := by decide +kernel


def case82 : Cover := (.cutA (.cutJ (.leaf 436062305 615541551 670820263 881816366)
(.cutK (.leaf 430066036 554026796 614055469 872476694)
(.leaf 420611677 621607527 680253952 825002823)))
(.cutJ (.cutK (.leaf 448908751 583993496 598156937 852440742)
(.leaf 440143513 652099237 662163704 802265386))
(.cutK (.cutP (.leaf 454403889 567076350 583261791 857367376)
(.leaf 429245627 558749175 562517027 812294745))
(.leaf 463707391 661012280 676095238 807645871))))

lemma case82_ok : check case82 ⟨268435456,536870912,53687091,107374182,0,268435456,603979776,805306368⟩ = true := by decide +kernel


def case83 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 449165758 359262818 409076154 1055158679)
(.cutP (.leaf 432118677 372865949 417289545 1025869436)
(.leaf 420275988 371613774 414753556 1001424763)))
(.cutK (.leaf 456854595 356402054 398031490 1056317096)
(.cutP (.leaf 439615547 370050699 406238775 1027139641)
(.leaf 427547861 368812221 403836470 1002716316))))
(.cutJ (.cutK (.leaf 474891388 375707429 400906039 1051111575)
(.cutP (.leaf 456860396 389310613 407288518 1021302355)
(.leaf 443931448 387655416 404960123 996817044)))
(.cutK (.leaf 483980138 372140874 387547273 1052392643)
(.cutP (.leaf 465750254 385814576 393963744 1022703051)
(.leaf 452553501 384176905 391797552 998242308)))))
(.cutA (.cutJ (.cutK (.leaf 424366906 356525535 403663977 1005498021)
(.leaf 416890119 381148340 429109420 977064118))
(.cutK (.leaf 431599797 353691784 392891735 1006696834)
(.leaf 423939098 378171680 417956466 978377518)))
(.cutJ (.cutK (.leaf 447874470 372197481 395886318 1001374189)
(.leaf 440379542 397435793 420955974 972414641))
(.cutK (.leaf 456423917 368665469 382859116 1002701671)
(.leaf 448722262 393732096 407455172 973865052)))))

lemma case83_ok : check case83 ⟨268435456,402653184,0,53687091,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case84 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 424673301 397459010 442859683 997311863)
(.leaf 413245292 396398797 440289669 973304286))
(.cutP (.leaf 417833372 423129064 469332162 969500154)
(.leaf 406796521 422271686 466724317 945945039)))
(.cutK (.cutP (.leaf 431980617 394501269 431425752 998689594)
(.leaf 420335140 393454885 428993496 974704546))
(.cutP (.leaf 424963240 420020779 457520782 970980901)
(.leaf 413716402 419177565 455054810 947449264))))
(.cutJ (.cutK (.cutP (.leaf 449358996 414518233 432461551 992209414)
(.leaf 436859896 413030690 430074290 968159046))
(.cutP (.leaf 442461623 440775337 458538215 963849627)
(.leaf 430368723 439465139 456086143 940250360)))
(.cutK (.cutP (.leaf 458034306 410851067 418658490 993724510)
(.leaf 445275662 409381560 416439375 969700119))
(.cutP (.leaf 450935258 436927764 444263236 965473682)
(.leaf 438591099 435636403 441985303 941901544)))))

lemma case84_ok : check case84 ⟨268435456,402653184,0,26843545,268435456,402653184,503316480,603979776⟩ = true := by decide +kernel


def case85 : Cover := (.cutA (.cutJ (.cutK (.leaf 410036843 406879172 455451233 949394617)
(.leaf 403753423 433720162 482683937 922501581))
(.cutK (.leaf 416913940 403751608 443923241 950817875)
(.leaf 410470140 430434588 470787947 924029702)))
(.cutJ (.cutK (.leaf 433502899 423753477 446917215 944205554)
(.leaf 427192774 451149758 473765918 916761860))
(.cutK (.leaf 441651616 419869006 432949226 945773150)
(.leaf 435159743 447076489 459338884 918440665))))

lemma case85_ok : check case85 ⟨268435456,402653184,26843545,53687091,268435456,402653184,503316480,603979776⟩ = true := by decide +kernel


def case86 : Cover := (.cutA (.cutJ (.cutK (.leaf 464444901 353712872 387428744 1057470179)
(.cutP (.cutA (.leaf 429534231 353589723 384387104 1020547349)
(.leaf 443594585 361556046 377500684 1018564743))
(.leaf 434736375 366182409 393349947 1004001269)))
(.cutK (.leaf 471936268 351184023 377245994 1058617968)
(.cutP (.leaf 454343199 364926125 385427696 1029660789)
(.leaf 441840839 363713156 383272806 1005279682))))
(.cutJ (.cutK (.leaf 492923367 368830380 374846168 1053666040)
(.cutP (.leaf 474508242 382574734 381288350 1024094533)
(.leaf 461051446 380953419 379273873 999658147)))
(.cutK (.leaf 501721237 365755846 362762614 1054931840)
(.cutP (.leaf 483134019 379571068 369222959 1025476898)
(.leaf 469424839 377965083 367350449 1001064663)))))

lemma case86_ok : check case86 ⟨268435456,402653184,0,26843545,402653184,536870912,402653184,503316480⟩ = true := by decide +kernel


def case87 : Cover := (.cutA (.cutJ (.cutK (.leaf 438745172 351028345 382547701 1007890035)
(.leaf 430906380 375375567 407237748 979684154))
(.cutK (.leaf 445802524 348524102 372610713 1009077670)
(.cutP (.leaf 429507649 362482726 381007903 980984085)
(.leaf 417344035 361234015 378631519 956778070))))
(.cutJ (.cutK (.leaf 464844331 365387237 370468330 1004021116)
(.leaf 456944134 390296825 394600576 975305819))
(.cutK (.leaf 473135582 362342957 358675334 1005332603)
(.cutP (.leaf 455915066 376342329 365362594 976737047)
(.leaf 442604813 374701846 363257922 952498128)))))

lemma case87_ok : check case87 ⟨268435456,402653184,26843545,53687091,402653184,536870912,402653184,503316480⟩ = true := by decide +kernel


def case88 : Cover := (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 421642822 377189033 408495328 991923186)
(.leaf 435646299 385468678 401338413 989683614))
(.leaf 427346952 390692811 418133854 976097017))
(.cutP (.leaf 429561911 414627734 444173385 970521174)
(.leaf 418781208 414459708 442362269 947515908)))
(.cutK (.cutP (.leaf 440420504 383366695 405259181 996834138)
(.leaf 428987660 382915524 403510364 973309392))
(.leaf 431915107 410542556 440700885 961960807)))
(.cutJ (.cutK (.cutP (.cutA (.leaf 449403737 393476604 394410679 987565239)
(.leaf 462914518 401225821 387700636 985558082))
(.leaf 453574893 406001883 403453122 971230116))
(.cutP (.leaf 454121333 428171278 426895840 963426513)
(.leaf 442399385 427730105 425356628 940434461)))
(.cutK (.cutP (.leaf 466090085 395680267 386769539 990497625)
(.leaf 453650785 394967438 385329796 966984111))
(.leaf 457941942 423468378 423154667 955535856))))

lemma case88_ok : check case88 ⟨268435456,402653184,0,26843545,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case89 : Cover := (.cutA (.cutJ (.cutK (.leaf 423714482 400814891 432834868 952233154)
(.leaf 415990031 426190143 458383492 924638358))
(.leaf 428594260 410263468 436731125 949897554))
(.cutJ (.cutK (.leaf 449686747 416267656 419636251 947329418)
(.leaf 439542556 439737019 442910835 917571815))
(.leaf 453584310 422650466 419736316 943584877)))

lemma case89_ok : check case89 ⟨268435456,402653184,26843545,53687091,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case90 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 499715984 391180030 393188072 1047485873)
(.cutP (.leaf 480717557 404732577 397820041 1017217877)
(.leaf 466706932 402672125 395683594 992699058)))
(.cutK (.leaf 510137486 386942370 377690281 1048869184)
(.cutP (.leaf 490942399 400596290 382412717 1018726397)
(.leaf 476623592 398557186 380465598 994235238))))
(.cutJ (.cutK (.leaf 523658783 405758725 385872428 1044217789)
(.cutP (.leaf 503710972 419217676 388828706 1013541899)
(.leaf 488627565 416752718 386871643 988995420)))
(.cutK (.leaf 535342447 400885050 368395547 1045686639)
(.cutP (.leaf 515208492 414481133 371513470 1015139803)
(.leaf 499779376 412041178 369771437 990623989)))))
(.cutA (.cutJ (.cutK (.leaf 470493655 386891666 388526299 997684540)
(.leaf 462976637 412672723 413240161 968262070))
(.cutK (.leaf 480298241 382696102 373416922 999120014)
(.leaf 472554971 408281013 397568742 969826563)))
(.cutJ (.cutK (.leaf 492251786 400691763 381540334 994363045)
(.leaf 484708651 426951961 405915631 964529721))
(.cutK (.leaf 503247367 395867463 364506428 995889611)
(.leaf 495461232 421910717 388235496 966189669)))))

lemma case90_ok : check case90 ⟨402653184,536870912,0,53687091,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case91 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 473154656 430481032 422615747 987653951)
(.leaf 459588288 428564720 420396564 963568628))
(.cutP (.leaf 466192794 457250320 448316334 958813391)
(.leaf 453047019 455486909 446006364 935178443)))
(.cutK (.cutP (.leaf 483143099 426149143 406638945 989281558)
(.leaf 469277340 424255176 404617197 965225543))
(.cutP (.leaf 475958077 452712397 431776769 960553803)
(.leaf 462521816 450972712 429672398 936949530))))
(.cutJ (.cutK (.cutP (.leaf 496081155 445442241 413263857 983560304)
(.leaf 481455864 443098932 411201211 959446421))
(.cutP (.leaf 489048111 472658333 438604996 954294493)
(.leaf 474857342 470444733 436426638 930630736)))
(.cutK (.cutP (.cutA (.leaf 491682063 427620624 385449715 978536705)
(.leaf 503625914 434686369 380296032 976852057))
(.leaf 492361257 438172383 393454715 961198998))
(.cutP (.leaf 500047758 467477032 419982910 956129598)
(.leaf 485529808 465292090 418040700 932499988)))))

lemma case91_ok : check case91 ⟨402653184,536870912,0,26843545,268435456,402653184,503316480,603979776⟩ = true := by decide +kernel


def case92 : Cover := (.cutA (.cutJ (.cutK (.leaf 456071222 439503445 438841054 939579175)
(.leaf 449727561 467380713 465326156 911653370))
(.cutK (.leaf 465436329 434905514 422614484 941266011)
(.leaf 458892088 462567689 448553402 913455690)))
(.cutJ (.cutK (.leaf 477769281 454231566 431173530 935427403)
(.leaf 471385756 482525597 457312449 907075940))
(.cutK (.leaf 488291861 448962357 412854295 937213210)
(.leaf 481691072 477018725 438363661 908979956))))

lemma case92_ok : check case92 ⟨402653184,536870912,26843545,53687091,268435456,402653184,503316480,603979776⟩ = true := by decide +kernel


def case93 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 520358292 383056316 363093234 1050242184)
(.cutP (.leaf 500983798 396810367 367892533 1020222588)
(.leaf 486367743 394790766 366119819 995758827)))
(.leaf 543333534 402901575 371481148 1057207702))
(.cutJ (.cutK (.leaf 546763010 396467383 352084281 1047142297)
(.cutP (.leaf 526463554 410197211 355343103 1016721996)
(.leaf 510703312 407779599 353796080 992236530)))
(.leaf 568846296 413737722 356925897 1052369805)))
(.cutA (.cutJ (.cutK (.leaf 489925076 378848532 359177992 1000544718)
(.leaf 481966334 404256636 382782129 971378189))
(.cutK (.leaf 499374909 375317621 345747260 1001958784)
(.cutP (.leaf 481267759 389325128 350852377 972917119)
(.leaf 466826322 387292864 348999570 948652085))))
(.cutJ (.cutK (.leaf 514010091 391493939 348597389 997402431)
(.cutP (.leaf 495202213 405348725 352121559 967833258)
(.leaf 479959411 402903258 350317995 943516265)))
(.leaf 537858560 411367973 355119092 1004189806))))

lemma case93_ok : check case93 ⟨402653184,536870912,0,53687091,402653184,536870912,402653184,503316480⟩ = true := by decide +kernel


def case94 : Cover := (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 476178806 408728464 381197745 983653237)
(.leaf 489197443 415995869 374892278 981842734))
(.leaf 478803963 420313169 389724472 966867719))
(.cutP (.leaf 477609967 440612118 410896493 957168188)
(.leaf 464959564 439903471 409602777 934187085)))
(.cutK (.cutP (.leaf 490635694 407029978 369762317 984894253)
(.leaf 477206335 406060055 368602388 961390067))
(.leaf 482857054 435379872 406961613 949852914)))
(.cutJ (.cutK (.cutP (.cutA (.leaf 501971856 423038640 368775226 980119418)
(.leaf 513894613 429276548 362493092 978133675))
(.leaf 503051550 433719537 376852954 962932885))
(.cutP (.leaf 500072497 452075439 396018237 951605913)
(.leaf 486509398 451106026 394948976 928633968)))
(.cutK (.cutP (.leaf 514099991 417525862 354056974 979903289)
(.leaf 499700104 416304245 353152804 956406922))
(.leaf 506698043 446393463 391958928 944789973))))

lemma case94_ok : check case94 ⟨402653184,536870912,0,26843545,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case95 : Cover := (.cutA (.cutJ (.cutK (.leaf 474644067 430694265 407285708 942937795)
(.leaf 462025028 452161983 428569624 911336886))
(.leaf 477424497 434033240 404039046 938001377))
(.cutJ (.cutK (.cutP (.leaf 488021062 431416877 375094995 938979950)
(.leaf 473243692 429103402 373209601 915127821))
(.leaf 483486400 463594725 415220814 905794266))
(.leaf 500164599 444529869 389486815 933027137)))

lemma case95_ok : check case95 ⟨402653184,536870912,26843545,53687091,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case96 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 420274567 380563397 426022239 965126606)
(.leaf 444040701 396434589 418828289 960601712))
(.cutA (.leaf 396286360 378171763 419640775 916407714)
(.leaf 417955813 393242636 412739399 911797235)))
(.cutP (.cutA (.leaf 406711314 434359736 479888568 910872211)
(.leaf 430427874 451336519 471905314 905266970))
(.leaf 418695790 466125595 511649826 880119228)))
(.cutK (.cutP (.cutA (.cutJ (.leaf 426467417 373184631 402041154 966458395)
(.cutK (.leaf 420354572 345779249 367520442 959838502)
(.leaf 413253909 370404668 391804078 932665936)))
(.cutJ (.leaf 451175160 387344288 389883736 962072017)
(.cutK (.leaf 445355599 358847960 354110817 956030768)
(.leaf 438204815 383968334 377714051 928352212))))
(.cutA (.leaf 409159639 372483832 398750900 919158154)
(.leaf 433087210 386205889 387528918 914835758)))
(.cutP (.cutA (.leaf 418083305 426274311 455498958 912592390)
(.leaf 441702950 439307135 440950365 905646092))
(.cutA (.leaf 396334678 426257127 450771173 867020234)
(.leaf 418149622 438748499 436690299 860110899)))))

lemma case96_ok : check case96 ⟨268435456,402653184,53687091,107374182,268435456,536870912,402653184,603979776⟩ = true := by decide +kernel


def case97 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 466841712 411254458 412033629 956558579)
(.leaf 488708514 425118688 405592809 952923117))
(.cutA (.leaf 438688698 407266087 406211004 907682976)
(.leaf 458522854 420342851 400015744 903988154)))
(.cutP (.cutA (.leaf 453172573 467115278 464363330 900275924)
(.leaf 474976365 481811789 457211414 895801938))
(.cutA (.leaf 426762405 463843629 458226490 853350703)
(.leaf 446575038 477657268 451229401 848815854))))
(.cutK (.cutP (.cutA (.cutJ (.leaf 474826687 400542128 378508601 958144160)
(.cutK (.leaf 469299477 371071092 341666871 952606402)
(.leaf 462101987 396629329 364628847 924479204)))
(.cutJ (.leaf 497458085 412872389 367839048 954605131)
(.leaf 507639789 408769678 352740097 956270723)))
(.cutA (.leaf 455946495 398967454 377036178 910962109)
(.leaf 477774203 410864931 367198518 907469443)))
(.cutP (.cutA (.leaf 464179229 451230963 427478537 899517381)
(.leaf 485567152 462177208 414947463 894069286))
(.cutA (.leaf 438862670 450147632 423640208 854013432)
(.leaf 458533179 460587254 411494814 848592003)))))

lemma case97_ok : check case97 ⟨402653184,536870912,53687091,107374182,268435456,536870912,402653184,603979776⟩ = true := by decide +kernel


def case98 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 411547906 449879133 496701553 942446255)
(.leaf 400879567 449234038 494051959 919357792))
(.leaf 413567274 491330275 545582287 916159693))
(.cutK (.cutP (.leaf 418511902 446613052 484519807 944025272)
(.leaf 407640933 445982709 482016225 920960995))
(.leaf 412934911 479658519 526197052 911822532)))
(.cutJ (.cutK (.cutP (.leaf 436118718 468082335 485514572 936237699)
(.leaf 424409171 466957799 482991680 913104600))
(.leaf 439026641 510802016 535782545 909385975))
(.cutK (.cutP (.leaf 443130617 462719930 469812871 937051499)
(.leaf 432082942 462554983 468149868 914590881))
(.leaf 436965804 495423476 512105151 903872780))))
(.cutA (.leaf 416770186 493102181 543391309 905060617)
(.cutJ (.leaf 433454136 509295555 530252195 896564624)
(.leaf 433034486 495805581 508190233 892274150))))
(.cutP (.leaf 445266184 570738125 628311301 903250329)
(.leaf 425930841 573798697 627368914 860243222)))

lemma case98_ok : check case98 ⟨268435456,402653184,0,53687091,268435456,402653184,603979776,805306368⟩ = true := by decide +kernel


def case99 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 422006406 444128361 482273477 936535141)
(.leaf 407157125 462906209 503065360 903350457))
(.leaf 418722663 446243239 480364582 927865827))
(.cutJ (.cutK (.leaf 447006172 458381148 466233214 929350379)
(.leaf 431711764 477287030 486952462 896081760))
(.leaf 444698478 459349835 462490944 921357311)))
(.cutA (.leaf 408971100 463641157 500061731 891395545)
(.leaf 433585708 477426069 484801417 884244602)))
(.cutP (.leaf 433998363 533873587 577708757 885993968)
(.leaf 413754727 536406260 576333273 842356041)))

lemma case99_ok : check case99 ⟨268435456,402653184,0,53687091,402653184,536870912,603979776,805306368⟩ = true := by decide +kernel


def case100 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 459783911 485038766 474919324 930713390)
(.leaf 447035779 483435691 472510485 907544675))
(.cutP (.leaf 453883382 513839733 502418851 903368818)
(.leaf 441510818 512402969 499903094 880680981)))
(.cutK (.cutP (.leaf 465612036 476421449 455256359 930134490)
(.leaf 453696933 475976163 453795072 907687102))
(.leaf 459977117 509880599 498967964 896875117)))
(.cutJ (.cutK (.cutP (.leaf 482565328 500862649 464851068 925763902)
(.leaf 468786121 498785532 462546866 902566840))
(.cutP (.leaf 475122270 528480708 491028163 897101528)
(.leaf 463102520 528007472 489491967 875210876)))
(.cutK (.cutP (.leaf 487110953 489017599 441641114 923999548)
(.leaf 474341229 488299926 440362563 901563246))
(.leaf 482011817 523177256 486661308 890667262))))
(.cutA (.cutJ (.leaf 456661539 526414114 521109975 890541592)
(.leaf 455095465 509682553 495365614 885385416))
(.cutJ (.cutK (.leaf 465513451 511824072 484327567 879492703)
(.leaf 460111017 542112237 512210912 852692356))
(.leaf 476152877 522415994 483333860 879274271))))

lemma case100_ok : check case100 ⟨402653184,536870912,0,53687091,268435456,402653184,603979776,704643072⟩ = true := by decide +kernel


def case101 : Cover := (.cutP (.cutA (.leaf 460929672 572674212 576517060 871457191)
(.leaf 483562681 587548718 566937515 864680224))
(.leaf 469126984 603214995 603098226 842276604))

lemma case101_ok : check case101 ⟨402653184,536870912,0,53687091,268435456,402653184,704643072,805306368⟩ = true := by decide +kernel


def case102 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 470946176 471473927 451341406 923011023)
(.leaf 455242190 490482883 471951027 889666863))
(.leaf 469578465 471404054 445907041 915599131))
(.cutJ (.cutK (.leaf 493866137 483539081 437457165 917375473)
(.leaf 477785188 502630797 457929366 883962961))
(.leaf 493398389 482529716 430468148 910468087)))
(.cutA (.leaf 457099274 490040394 470603094 877933716)
(.leaf 479553961 501623054 457337522 872322369)))
(.cutP (.leaf 482257186 558831028 543850179 870553434)
(.leaf 458464401 559987107 542843360 827020502)))

lemma case102_ok : check case102 ⟨402653184,536870912,0,53687091,402653184,536870912,603979776,805306368⟩ = true := by decide +kernel


def case103 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 430564064 527918738 575659196 876782613)
(.leaf 409109642 528256488 572366838 832021770))
(.leaf 422996300 611816782 675971507 817904979))
(.cutK (.cutP (.leaf 421558090 495412512 529260305 861351826)
(.leaf 400774878 497005237 527115028 817310641))
(.leaf 409371107 572551924 622053505 799374406)))
(.cutJ (.cutK (.cutP (.cutA (.leaf 441631083 527145107 520115764 847111402)
(.leaf 463346902 542528734 512226856 841781501))
(.leaf 449989384 557925124 551794795 817259789))
(.leaf 466284779 642701752 658973170 800070033))
(.cutK (.cutP (.leaf 464275933 517736074 496987905 846408294)
(.leaf 440168316 518070154 495376603 802479119))
(.leaf 453721039 596983601 594740388 784164545))))

lemma case103_ok : check case103 ⟨268435456,536870912,53687091,107374182,268435456,536870912,603979776,805306368⟩ = true := by decide +kernel


def case104 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 319162331 346810422 474921499 910695145)
(.leaf 308466680 401947833 537289258 867968614))
(.cutK (.cutP (.leaf 314149323 330351638 457364356 912432756)
(.leaf 298553056 329738455 446190630 865008111))
(.leaf 313662130 403601979 539440325 870030315)))
(.cutJ (.cutK (.leaf 355795037 384016481 462782713 890759404)
(.leaf 345734534 441789316 522337075 843566606))
(.cutK (.cutP (.leaf 353605753 367939238 446589963 893590259)
(.leaf 334308087 364659186 433268325 845751684))
(.leaf 356536260 445241785 527243838 846879167))))
(.cutA (.leaf 312911162 406175191 516954562 841956949)
(.leaf 351480499 442268246 500057685 818319093)))
(.cutP (.cutA (.leaf 322567091 529594045 675694630 853082158)
(.leaf 369524241 576499388 658579764 821245457))
(.leaf 370260200 612725613 731418952 811895230)))

lemma case104_ok : check case104 ⟨0,268435456,107374182,214748365,0,268435456,402653184,805306368⟩ = true := by decide +kernel


def case105 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 319520194 331698396 459137368 914165965)
(.leaf 303611478 331121131 447997445 866794926))
(.leaf 318822576 405251481 541584981 872085893))
(.cutK (.cutP (.leaf 324853559 333042140 460906004 915894807)
(.leaf 308636270 332500538 449799642 868576956))
(.leaf 323947266 406896382 543723284 874135403)))
(.cutJ (.cutK (.cutP (.leaf 364634212 370761917 450677982 896400659)
(.leaf 344665189 367535726 437336737 848655065))
(.leaf 367168139 448673128 532097470 850163661))
(.cutK (.cutP (.cutA (.leaf 338206180 340857493 416568874 881475969)
(.leaf 362163131 356069674 404075066 875862895))
(.leaf 354861737 370397525 441365123 851536867))
(.leaf 377627206 452083682 536900516 853420558))))
(.cutA (.leaf 323127551 409626864 521403561 846213111)
(.cutJ (.leaf 361900769 445818899 504898540 821736565)
(.cutK (.leaf 346870377 387023404 447860341 804339029)
(.leaf 338701717 448601263 508986660 763137360)))))
(.cutP (.cutA (.leaf 325592842 525289457 670111482 847826017)
(.leaf 378508949 571154207 656056647 816324953))
(.leaf 373177306 602568087 718780947 800364253)))

lemma case105_ok : check case105 ⟨0,268435456,107374182,214748365,268435456,536870912,402653184,805306368⟩ = true := by decide +kernel


def case106 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 388284480 415535393 452324638 875883741)
(.leaf 378700901 475083567 509571566 825578832))
(.cutK (.leaf 405388479 419984731 459137955 879458293)
(.leaf 395198486 480366635 517430752 829720486)))
(.cutJ (.cutK (.leaf 417284284 442540746 443085795 864349619)
(.leaf 408060222 503278782 498359681 811754776))
(.cutK (.leaf 440116361 448536861 452552178 868459508)
(.leaf 430153366 510362898 509190179 816481684))))
(.cutA (.leaf 385409265 471949508 485675853 800904769)
(.leaf 415454104 496751187 473121624 787527730)))
(.cutP (.cutA (.leaf 411517299 615206117 644961245 798215395)
(.leaf 449215289 647653864 633582098 780754255))
(.leaf 435402094 667763274 669807119 744157804)))

lemma case106_ok : check case106 ⟨268435456,536870912,107374182,214748365,0,268435456,402653184,805306368⟩ = true := by decide +kernel


def case107 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 405892877 404452220 444381940 882986399)
(.leaf 381846508 398545473 428786022 834995617))
(.leaf 411266896 485597438 525145633 833799268))
(.cutK (.cutP (.leaf 420907768 401127386 429066767 886469109)
(.leaf 396506476 399147965 424629966 838601871))
(.cutP (.leaf 408335563 457301544 483397129 836038703)
(.leaf 387005933 457937354 480438030 791548770))))
(.cutJ (.cutK (.cutP (.leaf 443216120 431805909 434042525 872490159)
(.leaf 415530998 425230722 421614323 824331035))
(.cutP (.leaf 433386529 491923126 489296134 821102547)
(.leaf 407360926 485893777 476185030 775146536)))
(.cutK (.cutP (.leaf 461830136 423796048 404522081 876444071)
(.leaf 433509687 420178224 400611875 828437102))
(.cutP (.leaf 445682942 477315478 453381133 821609601)
(.leaf 421260017 476808396 451070389 777239381)))))

lemma case107_ok : check case107 ⟨268435456,536870912,107374182,161061273,268435456,536870912,402653184,603979776⟩ = true := by decide +kernel


def case108 : Cover := (.cutA (.cutJ (.leaf 400988562 477308673 493171638 805169341)
(.cutK (.leaf 387219548 417702149 440209300 791184059)
(.leaf 379309425 481147289 499185924 747086936)))
(.cutJ (.leaf 435909638 503851825 483180742 792386165)
(.cutK (.leaf 423586666 443953257 433896998 780873676)
(.leaf 414440077 507155372 489803261 733547899))))

lemma case108_ok : check case108 ⟨268435456,536870912,161061273,214748365,268435456,536870912,402653184,603979776⟩ = true := by decide +kernel


def case109 : Cover := (.cutP (.cutA (.leaf 426242867 608902614 646547012 793533011)
(.leaf 469238871 640474284 639627588 776250385))
(.leaf 450702209 659872216 670993698 738315385))

lemma case109_ok : check case109 ⟨268435456,536870912,107374182,214748365,268435456,536870912,603979776,805306368⟩ = true := by decide +kernel


def case110 : Cover := (.cutP (.cutA (.leaf 551050138 227364068 358804051 1360878202)
(.leaf 643353858 257373674 335530586 1355613918))
(.cutA (.leaf 500886051 221614920 337420276 1252468116)
(.leaf 581327499 252235035 327109708 1247100821)))

lemma case110_ok : check case110 ⟨0,268435456,0,107374182,536870912,805306368,0,201326592⟩ = true := by decide +kernel


def case111 : Cover := (.cutP (.cutA (.leaf 396476044 226748377 370594899 1201725551)
(.leaf 436299233 243037245 352754902 1198461831))
(.leaf 420775695 250177348 383545932 1166957555))

lemma case111_ok : check case111 ⟨0,134217728,0,53687091,536870912,671088640,201326592,301989888⟩ = true := by decide +kernel


def case112 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 362501845 243999519 394732289 1133648886)
(.cutP (.cutA (.leaf 326948702 241844859 398572702 1096082707)
(.leaf 344596016 250837930 387686298 1093895225))
(.cutA (.leaf 318643407 241272960 393445405 1071055788)
(.leaf 335655186 250304866 383508272 1068838547))))
(.cutK (.leaf 364186036 244186979 395007599 1133911303)
(.cutP (.cutA (.leaf 327743547 241946565 398725554 1096230714)
(.leaf 346182737 250599634 386350036 1094176175))
(.cutA (.leaf 319414695 241375989 393599410 1071206168)
(.leaf 337194682 250069383 382193424 1069124031)))))
(.leaf 412352269 280957977 401023839 1139212003))
(.cutA (.cutJ (.cutK (.leaf 344424622 242422028 384337042 1082811475)
(.cutP (.cutA (.leaf 310418665 240686525 388279923 1046092704)
(.leaf 326806866 249754754 379268549 1043844933))
(.leaf 321784388 254324869 396430077 1030966115)))
(.cutK (.leaf 346011559 242614430 384616752 1083082588)
(.cutP (.cutA (.leaf 311166746 240790915 388435108 1046245521)
(.leaf 328299826 249522179 377975355 1044135072))
(.leaf 323263599 254547704 396750222 1031281729))))
(.leaf 391586603 280004442 394377452 1088599524)))

lemma case112_ok : check case112 ⟨0,134217728,0,53687091,536870912,671088640,301989888,402653184⟩ = true := by decide +kernel


def case113 : Cover := (.cutK (.cutP (.cutA (.leaf 400167201 227064591 371064860 1202164932)
(.leaf 443476164 242098223 347729609 1199260419))
(.leaf 427766908 250891352 384542827 1167897428))
(.cutP (.cutA (.cutJ (.cutK (.leaf 365866809 244374384 395282805 1134173628)
(.cutP (.cutA (.leaf 327253973 240928715 397195576 1094749295)
(.leaf 345118186 248065296 381881458 1091360702))
(.cutA (.leaf 318897188 240344875 392057862 1069700956)
(.leaf 336123853 247551442 377774652 1066320323))))
(.cutK (.leaf 362163840 240013953 388873689 1128066328)
(.cutP (.leaf 338489955 245100971 395628637 1090133256)
(.leaf 329760263 244320163 390358045 1064853256))))
(.leaf 412774065 274513913 389022098 1133855266))
(.cutA (.cutJ (.cutK (.leaf 347595434 242806771 384896355 1083353600)
(.cutP (.cutA (.leaf 310621852 239746159 386881727 1044715876)
(.leaf 327224101 247021003 373607086 1041343765))
(.leaf 322016343 252315642 393542318 1028119253)))
(.cutK (.leaf 343739740 238330642 378384005 1077042388)
(.leaf 326182170 249666705 392867100 1039629261)))
(.leaf 391796132 273633797 382599129 1083288683))))

lemma case113_ok : check case113 ⟨0,134217728,0,53687091,671088640,805306368,201326592,402653184⟩ = true := by decide +kernel


def case114 : Cover := (.cutJ (.cutK (.leaf 536231953 297781750 383307955 1210726009)
(.cutP (.cutA (.leaf 450276300 297362440 381029144 1135144216)
(.leaf 486857744 312794362 362909115 1131518900))
(.cutA (.leaf 426772277 295784913 375253722 1084445880)
(.leaf 460626598 310565188 357903857 1080751982))))
(.cutK (.leaf 549742357 295683058 373045620 1212227645)
(.cutP (.leaf 492722514 311343312 384076531 1141943524)
(.leaf 468187374 310499601 381426476 1091336923))))

lemma case114_ok : check case114 ⟨134217728,268435456,0,53687091,536870912,805306368,201326592,402653184⟩ = true := by decide +kernel


def case115 : Cover := (.cutJ (.cutK (.cutP (.leaf 400110423 247818251 372933197 1114967067)
(.leaf 379609966 245337361 362137961 1063101281))
(.cutP (.cutA (.cutJ (.cutK (.leaf 326624990 240762923 373778020 1032181053)
(.leaf 318365128 260083367 399055117 1006138674))
(.cutK (.leaf 328117247 240960562 374062344 1032461375)
(.leaf 319806415 260312276 399380873 1006459435)))
(.leaf 371183146 278971761 387377606 1038207451))
(.cutA (.leaf 319749334 259037566 388645758 993001954)
(.leaf 351155374 277853560 380011671 988058599))))
(.cutK (.cutP (.leaf 406712985 248551286 373947457 1115939167)
(.leaf 385832472 246090620 363170483 1064107717))
(.cutP (.cutA (.cutJ (.cutK (.leaf 329606773 241158136 374346554 1032741586)
(.leaf 318494919 258019159 396116542 1003245176))
(.leaf 326245939 248132345 382015387 1026214266))
(.leaf 371196240 272678219 375832022 1032947309))
(.cutA (.leaf 319538668 256680881 385325577 989732373)
(.leaf 350988475 271641049 368708533 982854582)))))

lemma case115_ok : check case115 ⟨0,134217728,53687091,107374182,536870912,805306368,201326592,402653184⟩ = true := by decide +kernel


def case116 : Cover := (.cutJ (.cutK (.leaf 482900211 294304219 375560898 1106355101)
(.cutP (.cutA (.leaf 403732191 294117201 369087546 1033963241)
(.leaf 434967730 308240328 352477152 1030196719))
(.cutA (.leaf 381169558 292351999 362517794 983718857)
(.leaf 409894170 305811622 346616135 979875456))))
(.cutK (.leaf 495018091 292238277 365723320 1107963060)
(.cutP (.leaf 444022014 309554530 378261427 1040950306)
(.leaf 420245246 308499835 374563679 990806344))))

lemma case116_ok : check case116 ⟨134217728,268435456,53687091,107374182,536870912,805306368,201326592,402653184⟩ = true := by decide +kernel


def case117 : Cover := (.cutP (.cutA (.leaf 567762099 228289047 360125269 1362030273)
(.leaf 672308114 253350373 316507153 1357549256))
(.cutA (.leaf 516020110 222590773 338788610 1253702012)
(.leaf 607663250 248273254 308871637 1249175961)))

lemma case117_ok : check case117 ⟨0,268435456,0,107374182,805306368,1073741824,0,201326592⟩ = true := by decide +kernel


def case118 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 444184322 243938874 382011721 1207959553)
(.leaf 422385293 241470301 371364401 1155480652))
(.cutP (.cutA (.leaf 354619615 241603194 389634595 1115057860)
(.leaf 395252665 252960334 358587525 1110343309))
(.cutA (.leaf 335885846 239884664 378721473 1063587610)
(.leaf 373621275 251520456 351642890 1058903012))))
(.cutK (.leaf 439870261 234632672 368235279 1181236914)
(.cutP (.leaf 381204518 245013509 382178382 1102598951)
(.leaf 360301754 242341337 370538133 1050033793))))
(.leaf 559929774 302119685 377635525 1197638896))
(.cutA (.cutJ (.cutK (.cutP (.leaf 400747278 238875546 360535841 1103089746)
(.leaf 379291518 236143891 349513434 1050796543))
(.cutP (.cutA (.leaf 317447268 238072086 367620236 1012285151)
(.leaf 352389592 249973355 344329100 1007633844))
(.cutA (.leaf 299319088 236157020 356319203 961169261)
(.leaf 331574279 248309687 336631554 956555067))))
(.cutK (.leaf 393586703 228768665 345210389 1074393061)
(.cutP (.leaf 339618071 239518796 358668831 997557274)
(.leaf 319176182 236531655 346552954 945180051))))
(.leaf 502933178 299886430 369916351 1092916486)))

lemma case118_ok : check case118 ⟨0,268435456,0,107374182,805306368,1073741824,201326592,402653184⟩ = true := by decide +kernel


def case119 : Cover := (.cutJ (.cutK (.leaf 859929797 365788535 429885970 1374693027)
(.cutP (.cutA (.cutJ (.cutK (.leaf 608973937 324898142 352243994 1204107351)
(.cutP (.leaf 562952845 353366992 368392144 1143117040)
(.leaf 533484706 350942585 366743775 1092297669)))
(.leaf 637289689 349566529 367131920 1208095251))
(.leaf 732175103 401781623 379416869 1214236425))
(.cutA (.cutJ (.cutK (.leaf 544931829 318884486 346931763 1099556177)
(.cutP (.leaf 504564521 348397962 364491013 1041681959)
(.leaf 476208699 345722797 361615995 991291149)))
(.leaf 573951782 346821671 363886011 1105266711))
(.leaf 659768745 398010327 378735123 1112691585))))
(.cutK (.leaf 894206832 348887293 381273930 1373523802)
(.cutP (.leaf 725033393 362263093 370825154 1212116609)
(.leaf 654251471 359966563 375970854 1107185289))))

lemma case119_ok : check case119 ⟨268435456,536870912,0,107374182,536870912,1073741824,0,402653184⟩ = true := by decide +kernel


def case120 : Cover := (.cutP (.cutA (.leaf 450783430 215243977 315249360 1143900849)
(.leaf 520023435 246323988 316336633 1138413103))
(.cutA (.leaf 400882376 208132367 292176435 1035137154)
(.leaf 459024441 235803232 290968353 1029506700)))

lemma case120_ok : check case120 ⟨0,268435456,107374182,214748365,536870912,805306368,0,201326592⟩ = true := by decide +kernel


def case121 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 359294576 242724272 351147587 1011373906)
(.leaf 339185202 239967258 339948389 959800654))
(.cutP (.cutA (.leaf 302526524 257692982 377728657 943247500)
(.leaf 331516485 276642747 372265993 938178739))
(.cutA (.leaf 285614653 256272365 366618501 893797830)
(.leaf 312279298 275331424 364125802 888597066))))
(.cutK (.cutP (.leaf 365146099 243499078 352199348 1012416979)
(.leaf 344675330 240765081 341020453 960882877))
(.cutP (.cutA (.leaf 302115143 255268773 374349740 939864664)
(.leaf 331186592 270515465 361215441 933036993))
(.cutA (.leaf 285010348 253776265 363177705 890295261)
(.leaf 311803903 269293859 353338451 883524560)))))
(.cutJ (.cutK (.leaf 430842085 290213000 365471137 1002449013)
(.cutP (.cutA (.leaf 359097609 290481196 355530626 933738254)
(.leaf 385418693 303270024 340306919 929813516))
(.cutA (.leaf 337529149 288495752 348111076 884050395)
(.leaf 361553657 300605473 333534486 880039668))))
(.cutK (.leaf 441620290 288196598 356125983 1004178020)
(.cutP (.leaf 396876160 307326414 370314350 940930639)
(.leaf 373934002 306024219 365493215 891352171)))))

lemma case121_ok : check case121 ⟨0,268435456,107374182,161061273,536870912,805306368,201326592,402653184⟩ = true := by decide +kernel


def case122 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 319303404 237053025 328525471 908399579)
(.leaf 299671256 233966436 316862576 857191515))
(.cutP (.leaf 307146018 282502035 382363698 864048643)
(.leaf 289459037 280584372 370748850 815270113)))
(.cutK (.cutP (.leaf 324442273 237875514 329619006 909523698)
(.leaf 304469581 234815444 317978867 858360530))
(.cutP (.leaf 305082231 276879303 374993590 856574348)
(.leaf 287026621 274788489 363224973 807526913))))
(.cutJ (.cutK (.leaf 379660602 280964150 339300017 899120007)
(.cutP (.leaf 353667220 315781098 375950721 851452954)
(.leaf 331524769 311572289 362651122 802408895)))
(.cutK (.leaf 389635574 282727544 341852513 900987725)
(.leaf 364636516 323802372 384610634 842103779))))

lemma case122_ok : check case122 ⟨0,268435456,161061273,214748365,536870912,805306368,201326592,402653184⟩ = true := by decide +kernel


def case123 : Cover := (.cutK (.cutP (.cutA (.leaf 464376500 216277742 316669992 1145229362)
(.leaf 543789830 242453838 299018121 1140650085))
(.cutA (.leaf 412974210 209232877 293655571 1036576411)
(.leaf 480825572 235754488 286763098 1031933385)))
(.cutP (.cutA (.cutJ (.cutK (.leaf 370617088 245749594 353176235 998612174)
(.cutP (.leaf 321288413 257526678 366750938 925058340)
(.leaf 302078222 254958584 354810838 874226346)))
(.leaf 350651296 247168808 349995378 967637914))
(.leaf 447284537 297147852 359854128 988615107))
(.cutA (.cutJ (.cutK (.leaf 327642498 239960615 329531197 894623321)
(.leaf 293183517 267411750 358682257 823636758))
(.leaf 305956262 240816700 323788387 860995581))
(.leaf 393180170 293807139 347250167 884839625))))

lemma case123_ok : check case123 ⟨0,268435456,107374182,214748365,805306368,1073741824,0,402653184⟩ = true := by decide +kernel


def case124 : Cover := (.cutJ (.cutK (.leaf 703175737 343437647 390886850 1156935004)
(.cutP (.cutA (.cutJ (.cutK (.leaf 482981663 312228146 339022888 995443532)
(.cutP (.leaf 448434131 342905776 358099662 941149274)
(.leaf 421258063 339934454 353921581 891283598)))
(.leaf 512664747 343708749 358272212 1003131723))
(.leaf 586962169 390954044 373192904 1009972268))
(.cutA (.cutJ (.cutK (.leaf 423286551 304808674 328340689 891877301)
(.leaf 410754695 359169015 380538298 841725100))
(.leaf 453579107 340156714 350137252 901851158))
(.cutJ (.leaf 498018663 378715675 358224370 904624836)
(.leaf 493944844 352803530 319823597 893498072)))))
(.cutK (.leaf 735817315 341495176 386007598 1157743868)
(.cutP (.cutA (.leaf 506672052 310079187 317054900 980895427)
(.leaf 558256334 321601201 283384729 974753331))
(.cutA (.leaf 443075900 304728323 307263438 877278689)
(.leaf 486222775 314378674 275790202 871259002)))))

lemma case124_ok : check case124 ⟨268435456,536870912,107374182,214748365,536870912,1073741824,0,402653184⟩ = true := by decide +kernel


def case125 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 318133610 259898520 423303819 1068639754)
(.leaf 335639002 269382107 411996428 1066070611))
(.cutA (.leaf 310220539 259538423 418169960 1044044235)
(.leaf 327106371 269068577 407832893 1041440806)))
(.cutP (.cutA (.leaf 310043115 279035501 448941901 1042055791)
(.leaf 327418810 289006062 437214529 1039078774))
(.cutA (.leaf 302498223 278906493 443807996 1017906937)
(.leaf 319269994 288931126 433070456 1014891277))))
(.cutK (.cutP (.cutA (.leaf 318899153 260014561 423476120 1068806778)
(.leaf 337033788 269010565 410455529 1066222919))
(.cutA (.leaf 310963630 259655949 418343564 1044213843)
(.leaf 328510145 268748320 406379469 1041662111)))
(.cutP (.cutA (.leaf 304721618 273376834 440629138 1033990151)
(.leaf 321216714 281456691 426050626 1029847769))
(.leaf 316051587 287920992 448856130 1018589624))))

lemma case125_ok : check case125 ⟨0,67108864,0,26843545,536870912,671088640,402653184,503316480⟩ = true := by decide +kernel


def case126 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 352930843 278342454 400553168 1063667404)
(.leaf 369996239 286998162 389651336 1061413714))
(.cutA (.leaf 343765902 277872303 396639632 1039006973)
(.leaf 360193040 286366566 385972739 1036725901)))
(.cutP (.cutA (.leaf 344588491 298410824 425335613 1036297717)
(.leaf 361262380 307226209 413717163 1033398436))
(.cutA (.leaf 335822015 298169137 421430400 1012075876)
(.leaf 352061001 306990813 410237406 1009346554))))
(.cutK (.cutP (.cutA (.leaf 353736176 276409268 396104987 1062459869)
(.leaf 370136565 283476258 382600431 1058977444))
(.cutA (.leaf 344613291 276030484 392341684 1037907135)
(.leaf 360412811 282979846 379126747 1034431949)))
(.cutP (.leaf 356308729 303085222 424374510 1034278696)
(.leaf 347358367 302997990 421250697 1010007762))))

lemma case126_ok : check case126 ⟨67108864,134217728,0,26843545,536870912,671088640,402653184,503316480⟩ = true := by decide +kernel


def case127 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 322107497 274441698 427384024 1029788705)
(.leaf 314109221 274001427 422163325 1005353086))
(.cutP (.leaf 314722567 295026590 454048273 1004592232)
(.leaf 307094463 294833326 448832523 980631682)))
(.cutK (.cutP (.cutA (.leaf 303108342 259288235 413172917 1019698758)
(.leaf 320079030 268475667 402243208 1017180441))
(.leaf 315400264 274123665 422337084 1005524168))
(.leaf 312881188 294993011 452474099 994384228)))
(.cutJ (.cutK (.cutP (.leaf 354318240 292607151 407763347 1023944169)
(.leaf 345136748 292247195 404397657 999439548))
(.cutP (.leaf 346743271 314075440 433550380 997864769)
(.leaf 337983607 313998360 430257604 973854927)))
(.cutK (.cutP (.leaf 354510165 289606554 402092045 1021523650)
(.leaf 345354421 289331474 398862492 997113575))
(.leaf 344023046 311263925 429823265 985825739))))

lemma case127_ok : check case127 ⟨0,134217728,26843545,53687091,536870912,671088640,402653184,503316480⟩ = true := by decide +kernel


def case128 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 317578685 311502615 484674893 1020544863)
(.leaf 310153158 311510374 479489399 996760787))
(.leaf 307948126 334658408 512516118 985988668))
(.leaf 314192971 324724817 498621968 1007412875))
(.cutJ (.cutK (.cutP (.leaf 348589044 328129264 456789341 1010501969)
(.leaf 340123361 328350582 453728813 986743312))
(.leaf 339114914 352636860 487888642 975814030))
(.cutK (.leaf 346067480 325635114 453630745 998685136)
(.leaf 331075369 340975420 471822363 963837336))))
(.cutA (.leaf 308864987 335257325 501912204 973078530)
(.leaf 340446850 353747425 481680259 963088664)))

lemma case128_ok : check case128 ⟨0,134217728,0,53687091,536870912,671088640,503316480,603979776⟩ = true := by decide +kernel


def case129 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 310970086 252201149 411858813 1057549623)
(.leaf 328262894 259434191 396471078 1054104284))
(.leaf 322561486 265531297 419139822 1041284132))
(.leaf 319803503 285691337 449225747 1029698576))
(.cutK (.cutP (.leaf 321678397 256582566 410641631 1052856148)
(.leaf 313336101 255921490 405280034 1027851310))
(.leaf 310701803 275844781 435148102 1016268770)))
(.cutJ (.cutK (.cutP (.leaf 364825150 279381763 393215780 1058844229)
(.leaf 355352574 279004334 390031218 1034071103))
(.leaf 353742723 300036421 420623055 1022352918))
(.cutK (.leaf 362228687 275821217 388893656 1046821480)
(.leaf 345116096 288695023 404835114 1010135610))))
(.cutA (.cutJ (.cutK (.leaf 319193903 271719777 422199881 1016564107)
(.leaf 303862182 285058068 438441042 980791286))
(.leaf 310437846 274947339 424119486 1002912701))
(.cutJ (.leaf 352956606 299795682 413950175 1009371181)
(.leaf 344036162 288163385 397890808 996914085))))
(.cutP (.cutA (.leaf 306526782 314615883 484449100 994037640)
(.leaf 341167936 329169804 455751905 986582072))
(.leaf 330319079 344562928 501497362 962924314)))

lemma case129_ok : check case129 ⟨0,134217728,0,53687091,671088640,805306368,402653184,603979776⟩ = true := by decide +kernel


def case130 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 406568707 309694545 391677739 1068172318)
(.leaf 395935787 309027843 388917846 1043460926))
(.cutP (.cutA (.leaf 376608468 314707765 401584230 1029616191)
(.leaf 391653452 321857899 390074992 1026103436))
(.leaf 384961261 328286659 410943576 1013422426)))
(.cutK (.leaf 412181869 311289671 393392517 1063325243)
(.cutP (.leaf 387504763 316274030 396667312 1026904764)
(.leaf 377405687 315929239 394056361 1002651345))))
(.cutJ (.cutK (.leaf 447071191 333855554 385129312 1063729267)
(.cutP (.leaf 424219485 341757385 389946294 1030194696)
(.leaf 413180864 341288193 387866561 1006149109)))
(.leaf 446114476 337456984 386027743 1057033635)))

lemma case130_ok : check case130 ⟨134217728,268435456,0,26843545,536870912,671088640,402653184,503316480⟩ = true := by decide +kernel


def case131 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 385420175 308342211 386063583 1018823656)
(.leaf 375022974 307636921 383113496 994264079))
(.cutP (.leaf 375138194 328063167 408345738 989457125)
(.leaf 365431743 327829548 405657937 965591011)))
(.cutK (.leaf 390944915 310462577 388090754 1014295766)
(.leaf 373839981 324399290 404289400 978488324)))
(.cutJ (.cutK (.leaf 423061546 331954598 380079935 1014295889)
(.leaf 409653379 350352112 400110623 982199822))
(.leaf 422559062 336482573 381481893 1008031317)))

lemma case131_ok : check case131 ⟨134217728,268435456,26843545,53687091,536870912,671088640,402653184,503316480⟩ = true := by decide +kernel


def case132 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 378409131 342793520 430446156 1001935654)
(.leaf 368874521 342746056 427859986 978197369))
(.leaf 369122786 367991012 462813965 967132365))
(.leaf 379081553 354828586 444912422 991202297))
(.cutJ (.cutK (.cutP (.leaf 407038697 356184037 406713578 994541101)
(.leaf 396435201 355867736 404538249 970819395))
(.leaf 397978989 382004180 440131588 959635952))
(.leaf 409674258 367529509 420658107 984714716)))
(.cutA (.leaf 370718151 368543646 457748328 954564971)
(.leaf 399720717 382000053 436130432 947205203)))

lemma case132_ok : check case132 ⟨134217728,268435456,0,53687091,536870912,671088640,503316480,603979776⟩ = true := by decide +kernel


def case133 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 404482513 299123437 376684161 1052615434)
(.leaf 386425208 312383274 392638268 1016024160))
(.leaf 398161529 299779558 375542240 1041596150))
(.leaf 444058549 323791736 368346177 1047193928))
(.cutA (.leaf 388244277 311630392 387361135 1003174308)
(.leaf 419699634 322527066 363579640 997779389)))
(.cutP (.cutA (.leaf 374601564 341575180 427401596 980156742)
(.leaf 406769951 353029953 402029958 974561235))
(.cutA (.leaf 354518880 341551373 421417402 931980236)
(.leaf 384292118 352434884 396860068 926416860))))

lemma case133_ok : check case133 ⟨134217728,268435456,0,53687091,671088640,805306368,402653184,603979776⟩ = true := by decide +kernel


def case134 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 310832518 280570159 425284296 981001630)
(.leaf 303954244 302257014 452461281 956769810))
(.leaf 312728740 294590060 441753188 981175386))
(.cutJ (.cutK (.leaf 341619819 299955125 412214148 975017606)
(.leaf 334625439 322637406 438756694 949914582))
(.leaf 343111886 311288038 423084935 972789478)))
(.cutA (.leaf 304937566 302334814 442162705 943853133)
(.leaf 335963088 323172109 432389241 937113711)))
(.cutP (.leaf 332050492 367350582 520604231 943962903)
(.leaf 316460364 367672480 509580341 897245839)))
(.cutK (.cutP (.cutA (.leaf 304538629 284390700 427478543 967353827)
(.leaf 336457290 299508309 407053128 960205537))
(.cutA (.leaf 288371280 283686387 416327369 918475687)
(.leaf 317963663 299170358 399636521 911378667)))
(.leaf 324149334 363240963 511142970 914924836)))

lemma case134_ok : check case134 ⟨0,134217728,53687091,107374182,536870912,805306368,402653184,603979776⟩ = true := by decide +kernel


def case135 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 371197569 315517111 392535959 969785968)
(.leaf 362041389 336850396 416017338 941828621))
(.leaf 372027204 323930413 398548146 965600354))
(.cutJ (.leaf 407172741 349682048 395425165 969697336)
(.leaf 399586638 335461292 376539070 959367917)))
(.cutA (.leaf 363361537 336677371 410559047 928915004)
(.leaf 389396248 348909230 390930086 921836356)))
(.cutP (.cutA (.leaf 351694953 369097508 451835087 907636979)
(.leaf 378575404 381988354 430933520 900318980))
(.leaf 368924545 401383513 482614305 876608574)))
(.cutK (.cutP (.cutA (.leaf 366905419 310822104 381319577 954045554)
(.leaf 395953058 321202671 358407599 948681538))
(.cutA (.leaf 346076215 309953723 374878311 905261294)
(.leaf 372828339 319813206 352817390 899933163)))
(.cutP (.leaf 371674194 370514803 446997760 899056410)
(.leaf 351451319 371101421 442863195 851609978))))

lemma case135_ok : check case135 ⟨134217728,268435456,53687091,107374182,536870912,805306368,402653184,603979776⟩ = true := by decide +kernel


def case136 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 334254112 402293874 583528207 970787171)
(.leaf 319541823 403461800 572598344 924595498))
(.leaf 317467356 465474050 653506598 905969665))
(.leaf 329642999 441923983 622640897 942712543))
(.cutJ (.cutK (.cutP (.cutA (.leaf 359174778 402501114 502616368 933103525)
(.leaf 388930953 416675785 479963955 925510915))
(.leaf 377153938 435752622 529961049 903170681))
(.leaf 379883034 502369452 617418777 883948452))
(.cutK (.cutP (.leaf 380301814 403780325 493337881 926189191)
(.leaf 360914349 405436089 490162419 879338598))
(.leaf 363715631 470496501 575545827 860416492))))
(.cutA (.leaf 320401678 471132064 630990646 878900236)
(.leaf 383444091 511014272 612508378 857649251)))

lemma case136_ok : check case136 ⟨0,268435456,0,107374182,536870912,805306368,603979776,805306368⟩ = true := by decide +kernel


def case137 : Cover := (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 319064154 265827222 420778713 1039388024)
(.leaf 356951698 277218951 389017172 1034502585))
(.cutA (.leaf 301961640 264650775 409490871 988987405)
(.leaf 337120616 276380641 381779421 984134509)))
(.cutP (.leaf 328636612 322045861 482026365 982830215)
(.leaf 311678111 321213194 470218397 933547337)))
(.cutK (.cutP (.cutA (.leaf 299302222 245239784 391086853 1011647392)
(.leaf 337971461 253832942 356581679 1008906891))
(.leaf 323531847 267594049 402282257 974940057))
(.leaf 319749297 315412005 470323930 953148177)))
(.cutJ (.cutK (.cutP (.leaf 434589106 311338022 381202079 1044127766)
(.leaf 410866356 310482553 377645428 993694686))
(.cutP (.leaf 396638263 340488676 415846062 971395430)
(.leaf 374765513 340433679 412087735 922202762)))
(.cutK (.leaf 432068215 301275243 372771985 1019607556)
(.leaf 392266490 331289611 408169691 946044563))))

lemma case137_ok : check case137 ⟨0,268435456,0,53687091,805306368,1073741824,402653184,603979776⟩ = true := by decide +kernel


def case138 : Cover := (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 285171317 263407699 397998403 938838956)
(.leaf 317707363 275462985 374152099 934022814))
(.leaf 307341531 287521929 410494928 904411152))
(.leaf 304715055 338788585 478781617 884596898))
(.cutK (.leaf 315304372 280720845 408076141 923580808)
(.leaf 283978967 313190816 444748523 852790217)))
(.cutJ (.cutK (.cutP (.leaf 387566199 309519417 373523496 943509680)
(.leaf 364707845 308439038 368814087 893599957))
(.leaf 366413676 362651840 439154115 873354658))
(.leaf 386158428 330735994 397929341 916844730)))

lemma case138_ok : check case138 ⟨0,268435456,53687091,107374182,805306368,1073741824,402653184,603979776⟩ = true := by decide +kernel


def case139 : Cover := (.cutP (.cutA (.leaf 315167999 417367236 590356648 913477416)
(.leaf 388298190 437887541 534129783 901716539))
(.leaf 362352522 479046365 623893180 849895966))

lemma case139_ok : check case139 ⟨0,268435456,0,107374182,805306368,1073741824,603979776,805306368⟩ = true := by decide +kernel


def case140 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 479328518 348805175 367462573 1059760505)
(.leaf 460867549 363750584 384348597 1023840692))
(.leaf 476850363 349039050 364664790 1051528870))
(.leaf 519259105 375414270 367382556 1054807158))
(.cutA (.cutJ (.cutK (.leaf 452771555 346168831 363060813 1010259782)
(.leaf 436415635 362471057 380621793 975870934))
(.leaf 450985883 347560736 360882339 1002549090))
(.leaf 491217555 373723875 364340582 1006234699)))
(.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 434479641 368470978 385195790 988092293)
(.leaf 422815214 367887704 383383062 964384260))
(.leaf 425675666 394856862 419483581 953096527))
(.leaf 439012760 379235769 398678460 979035527))
(.cutJ (.cutK (.cutP (.leaf 460750078 379794217 365585914 982418028)
(.leaf 448038778 378947184 364097721 958721404))
(.leaf 452222958 406697102 400592602 947341110))
(.leaf 467103083 390075086 378670886 974022021)))
(.cutA (.leaf 427450199 394300992 416470520 940785166)
(.leaf 453923630 405597162 398494677 935134974))))

lemma case140_ok : check case140 ⟨268435456,402653184,0,53687091,536870912,671088640,402653184,603979776⟩ = true := by decide +kernel


def case141 : Cover := (.cutK (.cutP (.leaf 514488805 357888573 366488122 1055352230)
(.leaf 486927269 356628293 365071534 1005897258))
(.cutP (.cutA (.leaf 437622923 363663076 379196857 969644091)
(.leaf 467145142 373578069 358551978 965288681))
(.leaf 448505697 387861470 399403680 934787173)))

lemma case141_ok : check case141 ⟨268435456,402653184,0,53687091,671088640,805306368,402653184,603979776⟩ = true := by decide +kernel


def case142 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 547724017 386219912 350894456 1049930708)
(.leaf 574841072 396264377 335770894 1045578290))
(.cutA (.leaf 517483977 384041745 348428498 1001373491)
(.leaf 542466025 393606196 333827248 997033889)))
(.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 485879685 390270009 347638898 977386197)
(.leaf 472140158 389163356 346444210 953699189))
(.leaf 477644107 417647722 383237188 942236179))
(.leaf 493967946 400152431 360389001 969563302))
(.cutJ (.cutK (.leaf 520598961 411623274 350078465 972893205)
(.leaf 501971551 427811642 367236299 937676991))
(.leaf 519641754 409555135 343628381 965571870)))
(.cutA (.leaf 479173077 416013190 381985566 930123494)
(.leaf 503240713 425653205 366766530 925647864))))
(.cutK (.leaf 594016856 397370470 363175967 1046051898)
(.cutP (.cutA (.leaf 495346938 382859433 339810077 961403723)
(.leaf 522256879 391577157 322734885 957916733))
(.leaf 499411371 403569686 357742804 925244444))))

lemma case142_ok : check case142 ⟨402653184,536870912,0,53687091,536870912,805306368,402653184,603979776⟩ = true := by decide +kernel


def case143 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.leaf 432909664 361320515 376671991 963490630)
(.leaf 425816313 346034659 356687241 953912468))
(.leaf 463974733 371997784 360878360 958029743))
(.cutA (.leaf 414103533 360045449 373160664 915661945)
(.leaf 437533399 370231371 356985794 910228241)))
(.cutP (.cutA (.leaf 404211565 393733117 411903728 893933831)
(.leaf 428632280 404484688 394491245 888313116))
(.leaf 415602628 421614234 439246379 861192314)))
(.cutK (.cutP (.leaf 459968226 355285663 363085498 956752476)
(.leaf 433626447 353853109 360512857 907949673))
(.cutP (.leaf 423488396 387248681 397083804 886998076)
(.leaf 399087390 386574319 394155649 839653029))))

lemma case143_ok : check case143 ⟨268435456,402653184,53687091,107374182,536870912,805306368,402653184,603979776⟩ = true := by decide +kernel


def case144 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 488157301 381832632 345531736 953187418)
(.leaf 511119413 390924541 331444904 948863873))
(.cutA (.leaf 459744138 379587143 342194230 905409031)
(.leaf 480798411 388213056 328613907 901105321)))
(.cutP (.cutA (.leaf 451878041 414369082 378492061 883326793)
(.leaf 473996763 423491247 363738944 878872829))
(.leaf 457498488 438523761 403097951 849229400)))
(.cutK (.cutP (.leaf 508763049 370160388 324393635 947551328)
(.leaf 478307229 367672801 322876257 898810367))
(.cutP (.leaf 470221099 401783241 356392046 877520341)
(.leaf 441864037 399938119 354423057 830251317))))

lemma case144_ok : check case144 ⟨402653184,536870912,53687091,107374182,536870912,805306368,402653184,603979776⟩ = true := by decide +kernel


def case145 : Cover := (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 417521662 429650736 459253509 918885841)
(.leaf 444941688 441582846 440224077 913053668))
(.leaf 429534519 458306813 483271497 887164595))
(.leaf 437307451 528153652 574889578 867487175))
(.cutK (.cutP (.leaf 438146586 422594312 439248979 913631739)
(.leaf 414381866 422867533 437171606 866874606))
(.leaf 421939924 490174804 524727846 847566653)))
(.cutJ (.cutK (.cutP (.cutA (.leaf 471203599 452601548 422668013 907879550)
(.leaf 496332799 462814783 406415871 903257672))
(.leaf 477192237 477356993 444083144 874743020))
(.cutP (.leaf 470608567 517370647 487636182 854706234)
(.leaf 445672089 517889387 486292930 810459854)))
(.cutK (.cutP (.leaf 491042069 439172313 394808640 903760777)
(.leaf 463056735 438142607 393577655 857073437))
(.leaf 475399027 507561401 482408227 837457869))))

lemma case145_ok : check case145 ⟨268435456,536870912,0,53687091,536870912,805306368,603979776,805306368⟩ = true := by decide +kernel


def case146 : Cover := (.cutA (.cutJ (.leaf 429938037 533877105 570054686 841764724)
(.leaf 412998192 494509696 518694715 820624413))
(.cutJ (.cutK (.cutP (.leaf 451205538 477055207 442712358 829432213)
(.leaf 425966304 476732890 440717523 784723778))
(.leaf 439072128 552338209 534155769 766870590))
(.leaf 462056965 509055806 477463254 810905277)))

lemma case146_ok : check case146 ⟨268435456,536870912,53687091,107374182,536870912,805306368,603979776,805306368⟩ = true := by decide +kernel


def case147 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 518884810 346687841 359122623 1035568985)
(.cutP (.leaf 458831961 355591507 359338587 962553657)
(.leaf 432060368 354264564 356957780 913427419)))
(.leaf 508163055 343399192 351061119 1014201410))
(.cutJ (.cutK (.leaf 580572284 361956537 318331838 1028756887)
(.cutP (.leaf 515339146 369586884 314511406 955511069)
(.leaf 483933307 367048433 313193534 906435584)))
(.leaf 572360325 355562320 306636536 1009833281)))
(.cutA (.cutJ (.cutK (.leaf 460332402 343428233 353575234 935074250)
(.leaf 421853022 376120570 388010902 864655167))
(.leaf 447199182 340218794 343644147 911537237))
(.cutJ (.cutK (.leaf 512543358 356407607 314843733 928356167)
(.leaf 471753680 388514190 347049733 857721616))
(.leaf 501613605 349899585 301371829 907247019))))

lemma case147_ok : check case147 ⟨268435456,536870912,0,107374182,805306368,1073741824,402653184,603979776⟩ = true := by decide +kernel


def case148 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 438339993 412849422 433095689 892614737)
(.leaf 404679781 452067968 475768584 826034382))
(.leaf 425441526 413639784 427836888 869825550))
(.cutJ (.cutK (.leaf 494801590 427203539 388262311 885359900)
(.leaf 458489500 465605170 428937003 818593653))
(.leaf 483770861 423898668 378191734 865154542)))
(.cutA (.leaf 403056050 454790949 470036422 797700397)
(.leaf 454414434 465368405 425388143 790577737)))

lemma case148_ok : check case148 ⟨268435456,536870912,0,107374182,805306368,1073741824,603979776,805306368⟩ = true := by decide +kernel


def case149 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 289333808 302108466 431279522 896165034)
(.leaf 318163955 323249093 424980615 889402744))
(.leaf 312652848 332867830 450279452 869051361))
(.leaf 310524931 388354097 519597441 851012654))
(.leaf 322872713 363701494 487445446 886247749))
(.cutJ (.cutK (.cutP (.cutA (.leaf 343651300 336379688 404201926 881439686)
(.leaf 367660068 348093841 385327704 874407007))
(.leaf 359782204 367165619 437149893 849233140))
(.leaf 362498087 428313367 512816081 830561284))
(.cutK (.cutP (.leaf 362082945 337416228 402605610 871062315)
(.leaf 340982253 336917939 397515640 822944523))
(.leaf 343861989 396315307 470638883 804636120))))
(.cutA (.leaf 311991794 390172975 496316230 822213966)
(.leaf 363469273 426033778 486748222 802595147)))
(.cutP (.leaf 367659162 540904806 672104141 823662254)
(.leaf 333620291 545535870 647663827 735480481)))
(.cutK (.cutP (.cutA (.leaf 305593987 337874878 453664688 854695273)
(.leaf 366966925 363837913 429023112 843996445))
(.leaf 345027983 386711837 477888367 784989318))
(.leaf 347030296 537929686 652717953 755647244)))

lemma case149_ok : check case149 ⟨0,268435456,107374182,214748365,536870912,1073741824,402653184,805306368⟩ = true := by decide +kernel


def case150 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 424817842 386203966 400744792 881439686)
(.leaf 400802649 385333963 397591427 834430352))
(.leaf 408307331 449068664 474858531 815275561))
(.cutK (.leaf 424015641 375373416 390382201 859524530)
(.leaf 390225654 411779293 426424365 792796443)))
(.cutJ (.cutK (.cutP (.leaf 464606064 402279877 367113235 869865644)
(.leaf 437129466 400382533 364877740 822944522))
(.leaf 449237201 466351160 443038978 803408661))
(.cutK (.leaf 467137879 389232819 355972398 850456933)
(.leaf 431647680 425055155 390074568 783483412))))
(.cutA (.cutJ (.leaf 399896913 451571219 467388177 787932952)
(.leaf 380030306 412616046 417473680 763972444))
(.leaf 448589972 466993091 440334735 776550924)))
(.cutP (.leaf 464557766 606345712 656987353 779443246)
(.leaf 414952218 599744706 620074418 692503129)))
(.cutK (.cutP (.cutA (.leaf 420777939 374899335 381249023 835718512)
(.leaf 468271371 385052097 343008569 829121631))
(.cutA (.leaf 365885908 373011611 369688774 737778871)
(.leaf 405301526 380800453 333323350 731339515)))
(.leaf 452660325 594757154 643784017 729282920)))

lemma case150_ok : check case150 ⟨268435456,536870912,107374182,214748365,536870912,1073741824,402653184,805306368⟩ = true := by decide +kernel


def case151 : Cover := (.cutK (.leaf 854177293 420281275 441003147 1355995677)
(.cutP (.cutA (.cutJ (.cutK (.leaf 610072289 399833435 410285916 1184440995)
(.cutP (.leaf 562614875 435599625 440535236 1117528775)
(.leaf 528332242 423924214 420317973 1066084630)))
(.cutK (.leaf 648987054 404406243 420912008 1186941274)
(.cutP (.leaf 598215091 431246358 422159023 1120730719)
(.leaf 563410496 425852976 420348014 1069417311))))
(.cutJ (.cutK (.leaf 648564602 427446775 413359351 1179996822)
(.cutP (.leaf 598670495 464532785 442603693 1111805398)
(.leaf 560133358 450184443 419552038 1060272776)))
(.cutK (.leaf 694109855 432055194 423872435 1182674914)
(.cutP (.leaf 640306317 458114529 418266587 1115208369)
(.leaf 601366430 451286646 416779123 1063825238)))))
(.cutA (.cutJ (.leaf 569745336 431564486 423556226 1090993797)
(.cutK (.leaf 570983544 381940590 382239024 1081596123)
(.cutP (.leaf 529056401 418369499 412072176 1018274021)
(.leaf 494815308 407053043 392814169 967320062))))
(.cutJ (.leaf 601686447 456122557 421525475 1085302006)
(.cutK (.leaf 607149841 405824983 383056628 1077214134)
(.leaf 589269786 462438071 434531546 1012604081))))))

lemma case151_ok : check case151 ⟨536870912,805306368,0,107374182,0,268435456,0,402653184⟩ = true := by decide +kernel


def case152 : Cover := (.cutK (.leaf 932535924 428435492 461188153 1360109362)
(.cutP (.cutA (.cutJ (.cutK (.leaf 679872063 391064657 375813788 1189400590)
(.cutP (.leaf 628817711 418893572 378582831 1123864943)
(.leaf 592302049 413531196 377614735 1072679619)))
(.leaf 744965347 433876033 386484117 1204675779))
(.cutJ (.cutK (.leaf 728819912 415152860 368678929 1185295979)
(.leaf 705628602 471409888 420190392 1118518397))
(.leaf 799410674 457418786 371208450 1199667975)))
(.cutA (.cutJ (.cutK (.leaf 601413244 379695045 371305538 1084261981)
(.cutP (.leaf 556754696 408049722 375838129 1021671818)
(.leaf 522177575 402433491 373237467 970861402)))
(.leaf 664555970 424280230 384039326 1100822645))
(.cutJ (.leaf 680059664 459062223 416824745 1092354108)
(.leaf 710177612 445020853 369752292 1095741678)))))

lemma case152_ok : check case152 ⟨536870912,805306368,0,107374182,268435456,536870912,0,402653184⟩ = true := by decide +kernel


def case153 : Cover := (.leaf 943331916 469763249 453482890 1347874315)

lemma case153_ok : check case153 ⟨805306368,1073741824,0,107374182,0,268435456,0,201326592⟩ = true := by decide +kernel


def case154 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 684611350 452877017 416809123 1176248910)
(.cutP (.leaf 632400776 491045450 445148884 1107002393)
(.leaf 589664781 474059335 419180671 1055400901)))
(.cutK (.leaf 736272796 457469260 427243962 1179064258)
(.cutP (.leaf 679580860 482498763 414948532 1110555163)
(.leaf 636632721 474283523 413709335 1059121473))))
(.cutJ (.cutK (.leaf 718447575 476364020 420539311 1173044961)
(.cutP (.leaf 664034425 515420296 448050661 1102913335)
(.leaf 617172198 495851256 419102243 1051257518)))
(.cutK (.leaf 775719691 480892147 430910875 1175967226)
(.cutP (.leaf 716271514 504699031 412067328 1106578258)
(.leaf 669456223 495156621 411018128 1055108273)))))
(.cutA (.cutJ (.leaf 631088790 478272980 419840160 1080537675)
(.cutK (.leaf 640648302 427576294 384132384 1073515884)
(.cutP (.leaf 595147870 465970156 411458282 1007841797)
(.leaf 553008304 449936810 387777646 956735037))))
(.cutJ (.leaf 658259907 498348028 418419126 1076490909)
(.cutK (.leaf 671742010 447459850 385383141 1070352327)
(.cutP (.leaf 624380267 485547938 408908927 1003784376)
(.leaf 578801827 468271853 385733638 952625552))))))

lemma case154_ok : check case154 ⟨805306368,1073741824,0,107374182,0,268435456,201326592,402653184⟩ = true := by decide +kernel


def case155 : Cover := (.cutK (.leaf 1035310849 480843553 482946916 1352273895)
(.cutP (.cutA (.cutJ (.cutK (.leaf 774124904 437085489 362380274 1181805346)
(.cutP (.leaf 717961716 464036791 353921746 1113988413)
(.leaf 672977563 455863593 353977938 1062718634)))
(.leaf 849185593 478728502 357697314 1195397912))
(.cutJ (.cutK (.leaf 816104754 457124015 356760759 1178797239)
(.cutP (.leaf 757660192 483402695 343229122 1110096362)
(.leaf 708737045 473903360 343711123 1058807740)))
(.leaf 894763351 498094562 345650152 1191706943)))
(.cutA (.cutJ (.leaf 719034432 479888567 410535639 1087919356)
(.leaf 751662319 463603937 357052993 1091433881))
(.cutJ (.leaf 754830658 498659911 404854801 1084127723)
(.leaf 789478924 480343034 345674934 1087731487)))))

lemma case155_ok : check case155 ⟨805306368,1073741824,0,107374182,268435456,536870912,0,402653184⟩ = true := by decide +kernel


def case156 : Cover := (.cutJ (.cutK (.leaf 679130460 374176342 366345521 1136774886)
(.cutP (.cutA (.leaf 532649021 416098010 396361705 990428930)
(.leaf 563000297 437347301 392839039 984787684))
(.cutA (.leaf 463610935 395026636 359838254 887079826)
(.leaf 487097096 412160886 353334368 881221284))))
(.cutK (.leaf 743985659 382416097 382480750 1141599620)
(.cutP (.cutA (.cutJ (.leaf 562604319 422114473 406371942 993991970)
(.leaf 587698728 414312397 378408786 997481408))
(.cutJ (.leaf 597776371 444536292 404958123 988592354)
(.leaf 625388662 432391646 364981165 992298119)))
(.cutA (.leaf 515086711 407121641 377969962 894779478)
(.leaf 546573721 426492467 374893547 889463014)))))

lemma case156_ok : check case156 ⟨536870912,805306368,107374182,214748365,0,536870912,0,402653184⟩ = true := by decide +kernel


def case157 : Cover := (.cutJ (.cutK (.leaf 734643661 407896070 362476776 1128471272)
(.cutP (.cutA (.leaf 590722985 456323323 389702717 980062815)
(.leaf 616137889 473367610 386872141 976047461))
(.leaf 556810453 459328237 376773188 893282587)))
(.cutK (.leaf 811944838 418737844 384732981 1133705639)
(.cutP (.cutA (.cutJ (.leaf 629879888 464630523 403841663 984055587)
(.leaf 659470062 448427310 353012847 987923445))
(.cutJ (.leaf 658806515 480978558 398414320 980189229)
(.leaf 690391092 462744334 342265622 984179951)))
(.cutA (.leaf 575018440 443691458 372165963 884991899)
(.leaf 600804510 459059114 369705911 881178479)))))

lemma case157_ok : check case157 ⟨805306368,1073741824,107374182,214748365,0,536870912,0,402653184⟩ = true := by decide +kernel


def case158 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 489434957 438349199 444278601 1034925258)
(.leaf 482167254 465520156 470719691 1003326066))
(.cutK (.leaf 506089621 440150489 447133100 1036533709)
(.leaf 498472443 467563621 473850139 1005079030)))
(.cutJ (.cutK (.leaf 505940527 453962455 445037075 1031952206)
(.leaf 498701913 481622812 471486304 1000012649))
(.cutK (.leaf 524514148 455824921 447945356 1033634828)
(.leaf 516899059 483744001 474683492 1001843581))))
(.cutA (.leaf 488306885 457330307 455297334 991972239)
(.leaf 505205165 472346327 455343588 988733285)))
(.cutP (.cutA (.cutJ (.leaf 488805901 522911592 526211847 977448416)
(.cutK (.leaf 491449056 495988000 501431719 974333071)
(.leaf 484973589 525414482 529869084 944319621)))
(.cutJ (.leaf 505810492 539916590 526986140 973502515)
(.cutK (.leaf 509867876 512647654 502282341 970756613)
(.leaf 503376446 542525166 530733216 940399348))))
(.cutA (.leaf 474851772 515071542 509672467 931242292)
(.leaf 491771255 530898899 509566848 927317720))))

lemma case158_ok : check case158 ⟨536870912,671088640,0,53687091,0,134217728,402653184,603979776⟩ = true := by decide +kernel


def case159 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 519982432 432475174 422500726 1038124762)
(.cutP (.leaf 499519105 445426002 423254601 1006811220)
(.leaf 484194162 442488849 420897100 982173582)))
(.cutK (.leaf 533533125 425630271 399826019 1039698708)
(.cutP (.leaf 512848724 438774664 400897072 1008523021)
(.leaf 497104345 435875584 398840782 983919754))))
(.cutJ (.cutK (.leaf 539765588 447059019 420375122 1035296396)
(.cutP (.leaf 518352663 459748002 419356071 1003649448)
(.leaf 502059235 456403902 417089133 978987118)))
(.cutK (.leaf 554591631 439333581 395245593 1036937317)
(.cutP (.leaf 532975244 452269289 394667649 1005430780)
(.leaf 516221420 448969476 392741542 980805829)))))
(.cutA (.cutJ (.leaf 502644684 453956591 443109329 993745861)
(.cutK (.leaf 500760948 419724227 395245559 989735553)
(.leaf 493461809 446674673 420049374 959395430)))
(.cutJ (.leaf 520977607 468203085 441010514 990585210)
(.cutK (.leaf 519760790 432652218 390885659 986931521)
(.leaf 512443208 459997734 415462474 956258718)))))

lemma case159_ok : check case159 ⟨536870912,671088640,0,53687091,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case160 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 504695001 487600552 475149252 976199090)
(.leaf 497922453 516654282 502786902 946312020))
(.cutK (.cutP (.leaf 505436185 465685109 425753518 978041305)
(.leaf 490152851 462883674 423555864 953867961))
(.cutP (.leaf 498600299 493570116 451507795 948277106)
(.leaf 483754315 490873224 449156575 924552120))))
(.cutJ (.cutK (.cutP (.leaf 511209564 487379608 444855335 972698824)
(.leaf 495377708 484107867 442404857 948463481))
(.leaf 517614146 532556429 500407904 942469860))
(.cutK (.cutP (.leaf 525503792 479569853 419278175 974612473)
(.leaf 509223921 476346752 417186782 950417039))
(.cutP (.leaf 518603055 507816505 444787056 944507687)
(.leaf 502773541 504676562 442516157 920760754)))))
(.cutA (.cutJ (.leaf 488584069 511514400 496857613 933285167)
(.cutK (.leaf 486743208 474625832 445721837 929787716)
(.leaf 480559465 503569647 472259844 900934463)))
(.cutJ (.leaf 506893323 526521400 494469930 929444492)
(.cutK (.leaf 505696957 488314475 440903184 926313615)
(.leaf 499478154 517593192 467205505 897120111)))))

lemma case160_ok : check case160 ⟨536870912,671088640,0,53687091,134217728,268435456,503316480,603979776⟩ = true := by decide +kernel


def case161 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 521840962 468848816 445869517 1029245842)
(.leaf 514622090 496948385 472332152 997000208))
(.cutK (.leaf 542315886 470764998 448841715 1030993598)
(.leaf 534694817 499139093 475605807 998899281)))
(.cutJ (.cutK (.leaf 537171045 483056364 446765405 1026771732)
(.leaf 529963475 511550577 473245798 994249398))
(.cutK (.cutP (.leaf 543831005 468830616 419028793 1028576945)
(.leaf 525714381 464604148 416672599 1003429361))
(.leaf 551890910 513802338 476603460 996208295))))
(.cutA (.leaf 521458685 486590344 455460038 985788204)
(.leaf 537104191 500118747 455635636 983098613)))
(.cutP (.cutA (.cutJ (.leaf 522153484 556044843 527850648 969923996)
(.cutK (.leaf 527647728 528471139 503226926 967505795)
(.leaf 521132134 558749212 531696440 936840034)))
(.cutJ (.leaf 537875353 571361901 528792002 966663654)
(.cutK (.leaf 544820598 543517680 504250917 964537805)
(.leaf 538273502 574151807 532743232 933593691))))
(.cutA (.leaf 508030239 545857798 509542796 923757534)
(.leaf 523667225 560016413 509587454 920513038))))

lemma case161_ok : check case161 ⟨671088640,805306368,0,53687091,0,134217728,402653184,603979776⟩ = true := by decide +kernel


def case162 : Cover := (.cutA (.cutJ (.cutK (.leaf 558872852 460901569 418366481 1032716452)
(.cutP (.leaf 536517136 473293529 415606965 1000768784)
(.leaf 519266820 469549276 413423715 976085273)))
(.cutK (.leaf 574913884 452308367 390859012 1034414947)
(.cutP (.leaf 552379172 465005353 388680866 1002609421)
(.leaf 534630151 461311603 386878437 977966264))))
(.cutJ (.cutK (.leaf 577333571 474053226 416460794 1030353243)
(.cutP (.leaf 554043096 486118006 411991798 998132937)
(.leaf 535848879 481981697 409886545 973431234)))
(.cutK (.leaf 594528923 464606362 386648677 1032101331)
(.cutP (.cutA (.leaf 558452937 466413849 375014676 994786725)
(.leaf 567716501 472347186 372377323 993681999))
(.leaf 552361876 472959458 381232565 975365836)))))

lemma case162_ok : check case162 ⟨671088640,805306368,0,26843545,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case163 : Cover := (.cutA (.cutJ (.cutK (.leaf 522994102 453355484 413417814 982599007)
(.leaf 515979999 481406722 438730887 951477585))
(.cutK (.leaf 538053985 444862861 386703149 984372859)
(.leaf 530712661 472557852 411062041 953399839)))
(.cutJ (.cutK (.leaf 539522725 465743815 411613885 980199586)
(.leaf 532496153 494128104 436802040 948804196))
(.cutK (.leaf 555672475 456410253 382682732 982028377)
(.leaf 548302552 484414372 406831825 950783047))))

lemma case163_ok : check case163 ⟨671088640,805306368,26843545,53687091,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case164 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 529329240 501295205 440961723 969513406)
(.leaf 512552866 497602377 438568050 945256457))
(.cutP (.leaf 522688858 530229204 467202135 938977176)
(.leaf 506362608 526592902 464581927 915166622)))
(.cutK (.cutP (.leaf 544842537 492649329 413054182 971487503)
(.leaf 527580336 489012609 411063331 947273717))
(.cutP (.leaf 537870235 521211165 438326299 941076062)
(.leaf 521071400 517637615 436130813 917311129))))
(.cutJ (.cutK (.cutP (.leaf 546803482 514446747 437207809 966601719)
(.leaf 529095669 510342082 434865762 942326359))
(.cutP (.leaf 540104868 543681085 463309298 935787823)
(.leaf 522859703 539612826 460712407 911959106)))
(.cutK (.cutP (.leaf 563482712 504985030 407060568 968627016)
(.leaf 545254042 500944009 405165603 944398050))
(.cutP (.leaf 556432778 533820991 432103539 937937977)
(.leaf 538680550 529824567 429979617 914158380)))))

lemma case164_ok : check case164 ⟨671088640,805306368,0,26843545,134217728,268435456,503316480,603979776⟩ = true := by decide +kernel


def case165 : Cover := (.cutA (.cutJ (.leaf 524496583 540656421 492201126 925956832)
(.cutK (.leaf 523933124 501194905 436280197 923150833)
(.leaf 517673263 530763904 462356117 893651414)))
(.cutJ (.leaf 541430962 553989252 490036887 922775322)
(.cutK (.leaf 541484651 513331874 431835647 920258854)
(.leaf 535178401 543152058 457693444 890482886))))

lemma case165_ok : check case165 ⟨671088640,805306368,26843545,53687091,134217728,268435456,503316480,603979776⟩ = true := by decide +kernel


def case166 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 481693573 467594523 451941055 953515513)
(.leaf 451446124 456108177 431615092 904161799))
(.cutP (.leaf 470372416 526754464 506301411 895219522)
(.leaf 441753016 515160606 484336671 847773598)))
(.cutK (.cutP (.cutA (.leaf 486197552 451472892 442838345 946048071)
(.leaf 504250215 465290615 441529349 942912055))
(.leaf 482040194 463462050 444006445 908493259))
(.cutP (.cutA (.leaf 473361840 510080488 496704010 887659522)
(.leaf 491393723 524622084 495070202 883846300))
(.leaf 471342769 523842564 498407838 852736425))))
(.cutJ (.cutK (.cutP (.leaf 509750555 492600891 447969682 946242800)
(.leaf 475982642 478488047 425303173 896767278))
(.cutP (.leaf 498502966 552796004 501430793 886567751)
(.leaf 466423917 538316834 476748087 838995520)))
(.cutK (.cutP (.cutA (.leaf 521602517 478339967 440304954 940056799)
(.leaf 538289065 490680383 439153157 937445974))
(.leaf 512415313 487294791 440411590 901384707))
(.cutP (.cutA (.leaf 508714051 538303105 493535290 880382385)
(.leaf 525358692 551194487 492085505 877221540))
(.leaf 501721469 548664600 493821126 844259897)))))

lemma case166_ok : check case166 ⟨536870912,805306368,53687091,107374182,0,268435456,402653184,603979776⟩ = true := by decide +kernel


def case167 : Cover := (.cutK (.cutP (.cutA (.cutJ (.leaf 476434439 584290211 585116378 917725826)
(.cutK (.leaf 479003209 555829230 559150673 915060475)
(.leaf 473498125 587214023 589262310 886575147)))
(.cutJ (.leaf 493440937 602086618 585887477 913086141)
(.cutK (.leaf 497383425 573361491 560024653 910795267)
(.leaf 491850296 605137576 590142597 881965601))))
(.leaf 489018532 601808667 588545166 886011994))
(.cutP (.leaf 507477914 681241417 678704259 876571067)
(.leaf 479708206 668610064 651047162 832082828)))

lemma case167_ok : check case167 ⟨536870912,671088640,0,53687091,0,134217728,603979776,805306368⟩ = true := by decide +kernel


def case168 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 491671848 546687929 531288991 917171657)
(.leaf 485902707 577685413 560643504 888797370))
(.cutK (.cutP (.leaf 492296431 522423679 478157362 919251958)
(.leaf 477864790 519836927 475640469 895992874))
(.cutP (.leaf 486482964 552235457 505696349 890985123)
(.leaf 472443499 549763057 503001869 868208372))))
(.cutJ (.cutK (.leaf 511318353 562971180 528822512 912985931)
(.leaf 505499101 594319177 558088690 884268161))
(.cutK (.cutP (.leaf 512229880 537002252 471192730 915139735)
(.leaf 496827743 533950640 468728232 891859441))
(.cutP (.leaf 506343885 567116101 498490275 886529677)
(.leaf 491346926 564156649 495818323 863733090)))))
(.cutA (.cutJ (.leaf 476622449 573017394 553971350 875868107)
(.leaf 488580567 564626263 528163160 878114116))
(.cutJ (.leaf 494876957 588660923 551275982 871341470)
(.leaf 507984411 579254330 522658528 873668029))))

lemma case168_ok : check case168 ⟨536870912,671088640,0,53687091,134217728,268435456,603979776,704643072⟩ = true := by decide +kernel


def case169 : Cover := (.cutP (.cutA (.cutJ (.leaf 493491751 642487984 621848557 865958363)
(.leaf 498630920 625539176 589276837 864453476))
(.cutJ (.leaf 513515522 659730100 619115999 860798622)
(.cutK (.cutP (.leaf 500827583 598056036 526623679 858654463)
(.leaf 486294381 595278425 523778583 836398941))
(.leaf 499074778 639573019 582519599 827037888))))
(.leaf 510280346 673612904 654034066 837645212))

lemma case169_ok : check case169 ⟨536870912,671088640,0,53687091,134217728,268435456,704643072,805306368⟩ = true := by decide +kernel


def case170 : Cover := (.cutK (.cutP (.cutA (.cutJ (.leaf 509768234 618909787 586760236 908887515)
(.cutK (.leaf 515108145 589957397 561002962 906926990)
(.leaf 509538494 622076120 591132542 877789438)))
(.cutJ (.leaf 525458843 634837585 587719227 905069633)
(.cutK (.leaf 532211150 605688227 562069087 903402310)
(.leaf 526597504 638107097 592214618 873987827))))
(.leaf 520855047 631983959 586365767 876105735))
(.cutP (.cutA (.leaf 518318591 691353905 659783058 853584917)
(.leaf 535814087 708313928 661895451 849281757))
(.leaf 511436748 699626504 648309746 820833017)))

lemma case170_ok : check case170 ⟨671088640,805306368,0,53687091,0,134217728,603979776,805306368⟩ = true := by decide +kernel


def case171 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 516554583 560085909 494324045 909185027)
(.leaf 500655356 556509938 491461468 885839916))
(.leaf 524383975 609967586 555681572 880159663))
(.cutK (.cutP (.leaf 531420589 550683193 464496612 911400023)
(.leaf 515062213 547177700 462080431 888102621))
(.cutP (.leaf 525454473 581054047 491561124 882482070)
(.leaf 509514362 577620185 488908469 859669839))))
(.cutJ (.cutK (.cutP (.leaf 533907192 573810881 490292677 905717591)
(.leaf 517101582 569782509 487423217 882355070))
(.cutP (.leaf 528172908 604822498 518151164 876415158)
(.leaf 511784566 600836168 514991869 853537395)))
(.cutK (.cutP (.leaf 549900264 563538921 458045991 907983504)
(.leaf 532601678 559591813 455675102 884672441))
(.cutP (.leaf 543847303 594127323 484884832 878787754)
(.leaf 526980204 590232950 482249283 855963386)))))

lemma case171_ok : check case171 ⟨671088640,805306368,0,26843545,134217728,268435456,603979776,704643072⟩ = true := by decide +kernel


def case172 : Cover := (.cutA (.cutJ (.leaf 512411584 603342336 548713999 867239697)
(.cutK (.leaf 511893582 561250748 489285251 864924744)
(.leaf 506557227 592637641 517060085 836991275)))
(.cutJ (.leaf 529265176 617143186 546269116 863505196)
(.cutK (.leaf 529345810 573860546 484401434 861479841)
(.leaf 523951315 605439575 511952873 833271700))))

lemma case172_ok : check case172 ⟨671088640,805306368,26843545,53687091,134217728,268435456,603979776,704643072⟩ = true := by decide +kernel


def case173 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 518942914 642501911 585702523 851921267)
(.leaf 513904986 675896079 616543834 824487223))
(.cutK (.cutP (.leaf 518054417 610263435 518451091 853428914)
(.leaf 504392129 608948876 516608014 832031676))
(.leaf 516989140 652583306 576106153 821761451)))
(.cutJ (.cutK (.leaf 537080267 657477252 583347089 847902142)
(.leaf 531970090 691076815 614111133 820197346))
(.cutK (.cutP (.leaf 534557848 621584087 510645001 848695362)
(.leaf 520402355 620226714 508940705 827406394))
(.leaf 534176581 664668830 569996767 816981100))))
(.cutA (.leaf 518982873 675338706 618138382 814322183)
(.leaf 537225248 689975076 616309493 810100859)))

lemma case173_ok : check case173 ⟨671088640,805306368,0,53687091,134217728,268435456,704643072,805306368⟩ = true := by decide +kernel


def case174 : Cover := (.cutA (.cutJ (.cutK (.leaf 482470664 615182158 592574246 840074982)
(.leaf 473740523 684100354 655499969 788197549))
(.cutK (.cutP (.leaf 491481142 599663363 580133848 845383309)
(.leaf 462395969 588019902 555941272 800187144))
(.leaf 503252766 695172680 673305250 793961272)))
(.cutJ (.cutK (.leaf 513179131 642508403 587839653 830056535)
(.leaf 504424896 711940768 649824057 776852875))
(.cutK (.cutP (.leaf 525627773 628377651 577843035 835639080)
(.leaf 492715216 613565835 550271175 790357992))
(.leaf 539608948 725052600 671431416 782885969))))

lemma case174_ok : check case174 ⟨536870912,805306368,53687091,107374182,0,268435456,603979776,805306368⟩ = true := by decide +kernel


def case175 : Cover := (.cutA (.cutJ (.cutK (.leaf 546743479 419513734 378918527 1041255834)
(.cutP (.leaf 525865360 432842640 380269097 1010214806)
(.leaf 509721554 429976310 378481128 985645522)))
(.cutK (.leaf 559617083 414038753 359609089 1042796419)
(.cutP (.leaf 538570728 427544626 361205646 1011886938)
(.leaf 522046845 424706681 359656941 987351258))))
(.cutJ (.cutK (.leaf 568996768 432508311 372292737 1038557988)
(.cutP (.leaf 547208027 445676237 372103314 1007188090)
(.leaf 530018995 442413571 370475850 982600073)))
(.cutK (.leaf 582987829 426465840 351285300 1040158792)
(.cutP (.leaf 561055287 439853923 351437953 1008921878)
(.leaf 543455178 436622673 350072480 984370357)))))

lemma case175_ok : check case175 ⟨536870912,671088640,0,26843545,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case176 : Cover := (.cutA (.cutJ (.cutK (.leaf 513179036 413672472 374892540 991356459)
(.leaf 505605781 440356000 398944400 961155972))
(.cutK (.leaf 525300302 408253657 356078319 992960164)
(.leaf 517469623 434702537 379403828 962896083)))
(.cutJ (.cutK (.leaf 533307234 425900644 368552875 988621366)
(.leaf 525699958 452958358 392294783 958090735))
(.cutK (.leaf 546488898 419920496 348090544 990290588)
(.cutP (.leaf 526176351 433384272 348567897 959898335)
(.leaf 509216611 430136954 346922535 935509904)))))

lemma case176_ok : check case176 ⟨536870912,671088640,26843545,53687091,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case177 : Cover := (.cutJ (.cutK (.cutP (.leaf 518163371 459486272 404358234 979860188)
(.leaf 502491157 456720286 402442872 955723024))
(.cutP (.leaf 511052856 487091840 429354262 950215459)
(.leaf 495828791 484433755 427299327 926528533)))
(.cutK (.cutP (.cutA (.leaf 515346637 441535330 375272960 975246305)
(.leaf 526847139 448176732 370375292 973713828))
(.leaf 514553353 451218229 382891465 957554777))
(.cutP (.cutA (.leaf 507882602 468368825 399006424 945530969)
(.leaf 519333143 475193276 393914379 943830703))
(.leaf 507641244 478687146 407027372 928478288))))

lemma case177_ok : check case177 ⟨536870912,603979776,0,26843545,268435456,402653184,503316480,603979776⟩ = true := by decide +kernel


def case178 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 525276586 460791793 386904618 970496982)
(.leaf 535791783 467298427 383020256 969065950))
(.leaf 522724633 469506151 394083638 952342166))
(.cutP (.leaf 532234999 500633079 420522801 946513623)
(.leaf 515992395 497538303 418584781 922808210)))
(.cutK (.cutP (.cutA (.leaf 538130554 454619278 365598160 972249527)
(.cutJ (.leaf 541195770 459098001 358173514 969960653)
(.leaf 547890256 456194135 347948539 970848773)))
(.leaf 535882836 463467894 372875991 954239500))
(.cutP (.cutA (.leaf 530523154 481764162 388923162 942185375)
(.leaf 540390181 487024061 383479606 940068671))
(.leaf 528885610 491239491 396579124 924823975))))

lemma case178_ok : check case178 ⟨603979776,671088640,0,26843545,268435456,402653184,503316480,603979776⟩ = true := by decide +kernel


def case179 : Cover := (.cutA (.cutJ (.cutK (.leaf 498627549 468028496 423874485 931679709)
(.leaf 492198350 496683535 449682399 902949622))
(.cutK (.leaf 510246671 462128423 403614724 933547936)
(.leaf 503585327 490526313 428713351 904937612)))
(.cutJ (.cutK (.leaf 518678268 480974693 416910548 928278934)
(.leaf 512198097 509942146 442400909 899209822))
(.cutK (.leaf 531332285 474482124 394850064 930215935)
(.leaf 524606593 503175492 419554907 901267251))))

lemma case179_ok : check case179 ⟨536870912,671088640,26843545,53687091,268435456,402653184,503316480,603979776⟩ = true := by decide +kernel


def case180 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 572158991 409131140 341747166 1044320735)
(.cutP (.leaf 550968042 422807642 343559856 1013539771)
(.leaf 534082714 419994483 342224711 989037324)))
(.leaf 593186357 423805015 343454586 1048034734))
(.cutJ (.cutK (.leaf 596573468 421107417 332020248 1041740106)
(.cutP (.leaf 574523223 434705550 332473944 1010632628)
(.leaf 556535045 431501084 331338562 986117176)))
(.leaf 616412248 433183262 330946334 1044127766)))
(.cutA (.cutJ (.leaf 552960119 429808919 361460663 1000636956)
(.leaf 560243782 420973311 342114256 999864349))
(.cutJ (.leaf 575768538 441396789 351667205 997749068)
(.leaf 581569579 429900629 330035151 995965398))))

lemma case180_ok : check case180 ⟨536870912,671088640,0,53687091,402653184,536870912,402653184,503316480⟩ = true := by decide +kernel


def case181 : Cover := (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 524923790 434677483 356053495 975894835)
(.leaf 535710055 439877818 349824951 973771333))
(.leaf 524586578 444586780 363778576 958398091))
(.cutP (.leaf 521555502 462668491 382134058 946629228)
(.leaf 507097661 461445675 381272044 923665008)))
(.cutK (.cutP (.leaf 536528989 427261727 339505403 975429209)
(.leaf 521180358 425794365 338836717 951939451))
(.cutP (.leaf 518140808 443430232 356339211 940250467)
(.leaf 503315715 442071304 355491157 917114216))))
(.cutJ (.cutK (.cutP (.cutA (.cutJ (.leaf 540562107 444888143 342207035 971754451)
(.leaf 539434867 435308853 329452154 968868285))
(.cutJ (.leaf 550624983 449718330 336282318 969836334)
(.leaf 549652183 439971181 323353100 967035320)))
(.leaf 544567278 454096015 351219647 953988105))
(.cutP (.leaf 542106104 472483659 369139175 942149947)
(.leaf 526773049 471015184 368469999 919192293)))
(.cutK (.cutP (.leaf 557970311 436318062 325983936 971395430)
(.leaf 541696271 434611233 325533281 947911300))
(.cutP (.leaf 539220322 452534439 342525185 936156952)
(.leaf 523487664 450925832 341883605 913027679)))))

lemma case181_ok : check case181 ⟨536870912,671088640,0,26843545,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case182 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 509891963 443252744 362998824 935201370)
(.leaf 494407448 440865990 361496529 911521970))
(.leaf 503976759 474145996 402751822 900834234))
(.leaf 521856754 454240513 375953679 928567249))
(.cutJ (.cutK (.cutP (.leaf 529009245 452528998 350645823 930797410)
(.leaf 513748167 450960812 349962830 907734540))
(.leaf 523546076 483910916 391069692 896369173))
(.cutK (.leaf 537577773 445973440 346090392 924545604)
(.leaf 519617646 463053127 363136752 890029211))))

lemma case182_ok : check case182 ⟨536870912,671088640,26843545,53687091,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case183 : Cover := (.cutA (.cutJ (.cutK (.leaf 590447233 444799562 365966739 1036089611)
(.cutP (.leaf 567767851 457780249 364299203 1004421875)
(.leaf 549550972 454127791 362824945 979818566)))
(.cutK (.leaf 605484043 438222185 343385098 1037740957)
(.cutP (.leaf 582691000 451468955 342166176 1006206807)
(.leaf 564035537 447850548 340975098 981642851))))
(.cutJ (.cutK (.leaf 611124500 456439142 359916352 1033821893)
(.cutP (.leaf 587574521 469210327 356829120 1001883073)
(.leaf 568348890 465175804 355501754 977267410)))
(.cutK (.leaf 627136880 449358010 335874576 1035515588)
(.cutP (.leaf 603508326 462443401 333351753 1003710296)
(.leaf 583820159 458445145 332327201 979136815)))))

lemma case183_ok : check case183 ⟨671088640,805306368,0,26843545,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case184 : Cover := (.cutA (.cutJ (.cutK (.leaf 552668970 437436252 362495801 986122009)
(.leaf 545023923 464824732 385939929 955292872))
(.cutK (.leaf 566846651 430926624 340506770 987846986)
(.cutP (.leaf 545735077 444230148 339642260 957157370)
(.leaf 527786796 440605753 338165887 932754469))))
(.cutJ (.cutK (.leaf 571296935 448333220 356699315 983828669)
(.leaf 563610565 476013989 379856767 952728275))
(.cutK (.leaf 586407799 441324476 333295251 985601143)
(.cutP (.leaf 564520812 454450635 331158787 954640754)
(.leaf 545606809 450457624 329844588 930226243)))))

lemma case184_ok : check case184 ⟨671088640,805306368,26843545,53687091,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case185 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 546112443 473613179 379215171 967696974)
(.leaf 556242144 479743681 375486634 966385979))
(.leaf 542187763 481525573 386091308 949257730))
(.cutP (.cutA (.leaf 538733442 501407724 403092437 937247497)
(.leaf 548816867 507683666 399217928 935798924))
(.leaf 535380182 509833367 410249442 919417762)))
(.cutK (.cutP (.cutA (.cutJ (.leaf 551689954 465079526 353503495 968605721)
(.cutK (.leaf 550904198 448810454 332142049 966999761)
(.leaf 547074632 462077851 342972837 951776224)))
(.cutJ (.leaf 561984967 470886734 348944452 967307522)
(.cutK (.leaf 561330639 454453290 327396716 965772436)
(.leaf 557475620 467791880 338124382 950480510))))
(.leaf 556380962 474988098 363363874 951209338))
(.cutP (.cutA (.leaf 550044552 492090834 378186374 938054511)
(.cutJ (.leaf 553019337 496974195 370873104 936135595)
(.leaf 552479782 486167118 355994571 933574846)))
(.leaf 547663045 501376442 385810475 920697376))))

lemma case185_ok : check case185 ⟨671088640,738197504,0,26843545,268435456,402653184,503316480,603979776⟩ = true := by decide +kernel


def case186 : Cover := (.cutK (.cutP (.cutA (.leaf 566184507 485697173 371832076 965129243)
(.cutJ (.leaf 566160629 489317980 364737127 962970678)
(.leaf 574141090 485525658 352111905 963923356)))
(.leaf 560912347 492840349 378438144 946431563))
(.cutP (.cutA (.leaf 558711841 513772703 395419276 934410961)
(.leaf 568422059 519682281 391694017 933079761))
(.leaf 554024486 521385848 402264489 916314265)))

lemma case186_ok : check case186 ⟨738197504,805306368,0,26843545,268435456,335544320,503316480,603979776⟩ = true := by decide +kernel


def case187 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 564167266 463056071 333633395 963691273)
(.leaf 560361471 476526645 344492558 948305065))
(.cutK (.leaf 571559519 459937848 322772316 964594386)
(.leaf 567678650 473343046 333398579 949237115)))
(.cutJ (.cutK (.leaf 573958347 468472230 329377058 962549231)
(.leaf 570127813 482005909 340144189 947100599))
(.cutK (.leaf 581594515 465270338 318264528 963462570)
(.leaf 576907084 477973846 328448815 947701193))))
(.cutA (.leaf 561995959 474486305 345749940 942851697)
(.leaf 571738605 479855942 341592195 941662761)))
(.cutP (.cutA (.cutJ (.leaf 562013305 501683241 365759727 934305302)
(.leaf 561625512 490699213 350659758 931815761))
(.cutJ (.leaf 570817344 506226501 360779904 932557611)
(.leaf 570578286 495073781 345471158 930135511)))
(.leaf 565148040 510319513 375376123 916716723)))

lemma case187_ok : check case187 ⟨738197504,805306368,0,26843545,335544320,402653184,503316480,603979776⟩ = true := by decide +kernel


def case188 : Cover := (.cutA (.cutJ (.cutK (.leaf 537954514 493141788 410253529 925178263)
(.leaf 531418574 522379147 435438428 895803775))
(.cutK (.cutP (.leaf 538581001 471436312 361886033 927172690)
(.leaf 521126037 467883747 360268479 903233279))
(.cutP (.leaf 531972001 499545948 385011847 897918612)
(.leaf 514986769 496072858 383238342 874461604))))
(.cutJ (.cutK (.leaf 556489509 504593739 403879276 922338976)
(.leaf 549893483 534063702 428769707 892687945))
(.cutK (.cutP (.leaf 557293662 481895845 352988062 924381322)
(.leaf 538884748 477957929 351518631 900430874))
(.cutP (.leaf 548938371 508525959 374867025 894070227)
(.leaf 532677342 506339202 374053865 871383169)))))

lemma case188_ok : check case188 ⟨671088640,805306368,26843545,53687091,268435456,402653184,503316480,603979776⟩ = true := by decide +kernel


def case189 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 620037597 432449458 322850209 1039369482)
(.cutP (.leaf 597158789 445947621 322025550 1007964855)
(.leaf 578092381 442357528 321079130 983439769)))
(.leaf 638582215 441941554 319299613 1040588315))
(.cutJ (.cutK (.leaf 642585033 443204857 314190468 1037183056)
(.cutP (.leaf 618906855 456584389 312162205 1005506723)
(.leaf 598788604 452615512 311394968 980974882)))
(.leaf 659753222 450140006 308428045 1037366738)))
(.cutA (.cutJ (.leaf 597627964 452319815 342426680 995103730)
(.leaf 601895253 438219489 318784939 992432673))
(.cutJ (.cutK (.leaf 601019191 435229883 312155000 987346457)
(.leaf 592776851 462406490 333471485 956521327))
(.leaf 621278047 445990246 308280965 989216766))))

lemma case189_ok : check case189 ⟨671088640,805306368,0,53687091,402653184,536870912,402653184,503316480⟩ = true := by decide +kernel


def case190 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.leaf 560469582 454377598 330541255 968009877)
(.leaf 559647959 444471650 317451361 965289248))
(.cutJ (.cutK (.leaf 567527601 450815627 316924635 966268647)
(.leaf 558247426 458874557 324975322 948512855))
(.leaf 569427947 448818440 311737702 963624016)))
(.cutA (.leaf 549941712 452440238 331377415 944706227)
(.leaf 559381576 456827521 325993285 942966577)))
(.cutP (.leaf 561771004 481600920 356945658 938096799)
(.leaf 545583339 479894719 356456998 915144764)))
(.cutK (.cutP (.leaf 578471926 444764322 313387797 967739823)
(.leaf 561296811 442824482 313139882 944260517))
(.cutP (.leaf 559389138 461019193 329632377 932446586)
(.leaf 542771825 459167952 329183258 909323363))))

lemma case190_ok : check case190 ⟨671088640,738197504,0,26843545,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case191 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 576872172 455142063 311585293 964606798)
(.leaf 567524215 463217263 319576582 946838256))
(.leaf 578997809 453019193 306203503 962034124))
(.cutJ (.cutK (.leaf 586017876 459323142 306406221 963019008)
(.leaf 576604675 467413259 314337633 945238225))
(.leaf 588363115 457081058 300840714 960514559)))
(.cutA (.leaf 568613702 461062371 320770675 941306180)
(.leaf 577643770 465152329 315702348 939719724)))
(.cutP (.cutA (.leaf 567435682 479955334 338160499 929266149)
(.leaf 576750923 484177402 332879964 927654161))
(.leaf 563574837 488153893 345159772 911464351)))
(.cutK (.cutP (.leaf 598081245 452660763 301627140 964411453)
(.leaf 580029953 450494434 301568372 940936305))
(.cutP (.leaf 578691942 468946321 317573810 929067833)
(.leaf 561213570 466859514 317304721 905949889))))

lemma case191_ok : check case191 ⟨738197504,805306368,0,26843545,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case192 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 547259694 461135187 339076432 926812484)
(.leaf 531186258 459344132 338585710 903755667))
(.leaf 542243338 492971617 380096385 892328251))
(.cutK (.leaf 556977767 454314340 334556510 920900443)
(.leaf 538724572 471418943 351326425 886331866)))
(.cutJ (.cutK (.cutP (.leaf 564692330 469138951 328216016 923189318)
(.leaf 547829009 467133162 327906530 900137735))
(.leaf 560115963 501399357 369765455 888653577))
(.cutK (.leaf 575505268 462099771 323770128 917581119)
(.leaf 556983660 479222151 340263048 882964509))))

lemma case192_ok : check case192 ⟨671088640,805306368,26843545,53687091,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case193 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 509675616 438111994 399469002 949635752)
(.cutJ (.leaf 514711858 446893632 388112009 944792462)
(.leaf 527431602 440720787 367415478 946648029)))
(.cutA (.leaf 477497987 432561461 394120942 900651112)
(.leaf 495654459 444000005 388499338 897621762)))
(.cutP (.cutA (.leaf 495873930 495527625 450408375 891767436)
(.leaf 515902116 508352252 443920421 888109704))
(.leaf 496879571 519191749 476914841 857551496)))
(.cutK (.cutP (.cutA (.cutJ (.leaf 519109315 424417068 357809504 951398760)
(.leaf 528404309 418131174 340329993 952090570))
(.cutJ (.leaf 539822478 435247916 348363234 948479266)
(.leaf 547945532 426617753 328675358 948202466)))
(.cutA (.leaf 498611661 421981987 357953044 904303083)
(.leaf 518502780 432391660 349245727 901418408)))
(.cutP (.cutA (.leaf 505923096 472257641 403247612 889193925)
(.leaf 525303269 481567899 392288998 884805153))
(.leaf 507327523 495515128 428631735 855108482))))

lemma case193_ok : check case193 ⟨536870912,671088640,53687091,107374182,268435456,536870912,402653184,603979776⟩ = true := by decide +kernel


def case194 : Cover := (.cutK (.cutP (.cutA (.cutJ (.leaf 532663224 458028045 382014845 942002968)
(.leaf 546347730 451317565 359768564 943920130))
(.cutJ (.leaf 549882336 468502140 376176899 939449133)
(.cutK (.leaf 547238665 433289179 330118266 935955342)
(.leaf 540302848 460804150 352025617 905897647))))
(.cutA (.leaf 513032426 454727588 383127819 894858979)
(.leaf 529671246 464805567 377986536 892328689)))
(.cutP (.cutA (.cutJ (.leaf 519208374 515949340 430854989 882599054)
(.leaf 532371556 508691112 406951236 884777479))
(.cutJ (.leaf 536357987 526849168 424356065 879496821)
(.leaf 550406332 519063447 398887396 881728446)))
(.leaf 530870245 540529840 462230874 849327406)))

lemma case194_ok : check case194 ⟨671088640,805306368,53687091,107374182,268435456,402653184,402653184,603979776⟩ = true := by decide +kernel


def case195 : Cover := (.cutK (.cutP (.cutA (.cutJ (.leaf 559640534 445428035 339450642 945808954)
(.leaf 566542249 434509097 317818897 944679024))
(.cutJ (.leaf 578606387 455013180 331028020 943356502)
(.leaf 584251558 441865583 307681522 941471109)))
(.cutA (.leaf 537492555 442158036 341029627 898778640)
(.leaf 555625995 451337615 333263612 896353188)))
(.cutP (.cutA (.leaf 543762653 490190268 381996421 880833330)
(.leaf 561354325 498195910 372306132 877221540))
(.leaf 540239552 510590076 405558639 845781378)))

lemma case195_ok : check case195 ⟨671088640,805306368,53687091,107374182,402653184,536870912,402653184,603979776⟩ = true := by decide +kernel


def case196 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 504488888 515654812 455257511 921302081)
(.leaf 489690077 513110938 453050840 898082604))
(.cutP (.leaf 494797687 541306149 479835480 891122884)
(.leaf 481993456 540555441 478414840 869243855)))
(.cutK (.cutP (.leaf 507675722 500628469 428856965 918520520)
(.leaf 494066235 499647169 427746224 896093590))
(.leaf 503114334 535440003 475087036 885121989)))
(.cutJ (.cutK (.cutP (.leaf 525583201 529504596 446095557 917257635)
(.leaf 509779426 526503393 443980988 894020640))
(.cutP (.leaf 513624516 553144648 469240096 885758853)
(.leaf 500049629 552127089 467924414 863889778)))
(.cutK (.cutP (.leaf 527354165 511357907 416814582 913597104)
(.leaf 512921275 510122208 415859661 891178161))
(.leaf 523329362 546778091 464165853 880138116))))
(.cutA (.cutJ (.cutK (.leaf 486275187 526310087 476364517 874985212)
(.leaf 480339760 556376920 503600849 847528265))
(.leaf 496259747 534134017 472004999 873815450))
(.cutJ (.cutK (.leaf 506218085 539848970 468763388 870904823)
(.leaf 498460618 568275970 494614482 842185723))
(.leaf 515467919 544946750 461305700 868909329))))

lemma case196_ok : check case196 ⟨536870912,671088640,0,53687091,268435456,402653184,603979776,704643072⟩ = true := by decide +kernel


def case197 : Cover := (.cutP (.cutA (.cutJ (.leaf 495720331 601247024 553770326 858637232)
(.leaf 492219362 577743067 520110149 852570586))
(.cutJ (.leaf 515514388 613893044 544629803 853214485)
(.leaf 512506812 589203300 509006389 847531196)))
(.leaf 508487445 627955486 581927174 828176227))

lemma case197_ok : check case197 ⟨536870912,671088640,0,53687091,268435456,402653184,704643072,805306368⟩ = true := by decide +kernel


def case198 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 515808685 494689817 424466870 912332201)
(.leaf 499380580 513847640 444780771 878857537))
(.leaf 516198572 492831699 416054312 905866639))
(.cutJ (.cutK (.cutP (.leaf 524737865 490130838 387449506 907792140)
(.leaf 509914533 488767897 386561114 885211415))
(.leaf 520069743 524233699 432416979 874260714))
(.leaf 538021966 502399490 402564356 901716539)))
(.cutA (.leaf 500995458 512292047 444900490 867299849)
(.leaf 521471164 522148249 433206204 862777720)))
(.cutP (.cutA (.leaf 496860551 554924917 491476467 846236216)
(.leaf 518413858 565368915 479211453 841587234))
(.leaf 499209302 579822849 513588278 814875748)))

lemma case198_ok : check case198 ⟨536870912,671088640,0,53687091,402653184,536870912,603979776,805306368⟩ = true := by decide +kernel


def case199 : Cover := (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 531897390 530116454 427887630 907533785)
(.leaf 541931947 536523118 423867740 905946734))
(.leaf 529086912 539043975 435302375 890322801))
(.cutP (.leaf 531650165 564095902 459178962 880918861)
(.leaf 517319427 562822411 457960010 859058374)))
(.cutK (.cutP (.leaf 546192876 521296115 405440145 909148531)
(.leaf 530954008 519815470 404631217 886736441))
(.leaf 542701026 557286291 453832459 875634144)))
(.cutJ (.cutK (.cutP (.cutA (.leaf 551776816 542733126 419925507 904426797)
(.leaf 561063320 548370588 415877697 902807051))
(.leaf 547645538 550804788 426985093 886941206))
(.cutP (.leaf 548919731 574247119 449600111 876529365)
(.leaf 533848624 572728698 448471419 854676335)))
(.cutK (.cutP (.leaf 564236770 530521784 394671655 905109015)
(.leaf 548210064 528805690 394000498 882702844))
(.cutP (.leaf 547658830 549762505 414447559 871543674)
(.leaf 532139507 548131939 413488708 849539169)))))

lemma case199_ok : check case199 ⟨671088640,805306368,0,26843545,268435456,402653184,603979776,704643072⟩ = true := by decide +kernel


def case200 : Cover := (.cutA (.cutJ (.cutK (.leaf 525376381 552524634 461493250 867192575)
(.leaf 515790110 579285730 486086150 837364343))
(.leaf 533827426 554949345 451175065 864475665))
(.cutJ (.cutK (.leaf 543784393 564411511 454527746 863799935)
(.leaf 532374298 589494996 477970512 832991075))
(.leaf 551386106 564224409 441561709 860449085)))

lemma case200_ok : check case200 ⟨671088640,805306368,26843545,53687091,268435456,402653184,603979776,704643072⟩ = true := by decide +kernel


def case201 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 529412738 603189702 512186289 848320693)
(.leaf 514810917 625594324 535928609 816602698))
(.leaf 531952130 599807054 498458726 842976325))
(.cutJ (.cutK (.leaf 547287873 613979367 503925070 843881718)
(.leaf 532475481 636444629 527624524 812119166))
(.leaf 550597932 609641234 488419192 838839019)))
(.cutA (.leaf 517025523 623896838 536815338 805617681)
(.leaf 534583915 634209490 529072843 801199691)))

lemma case201_ok : check case201 ⟨671088640,805306368,0,53687091,268435456,402653184,704643072,805306368⟩ = true := by decide +kernel


def case202 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 544103282 499294261 375018371 903683288)
(.leaf 528441901 497682835 374295689 881109800))
(.leaf 539894510 533875519 420763717 870099814))
(.cutK (.leaf 553825404 492711748 370938125 897954278)
(.leaf 536382991 511309936 389911727 864297135)))
(.cutJ (.cutK (.cutP (.leaf 562650652 507819422 363307134 899946795)
(.leaf 546171387 505968095 362740604 877379623))
(.leaf 558896384 542848166 409757561 866315421))
(.cutK (.leaf 573508120 501019497 359303907 894527756)
(.leaf 555763427 519629419 378021502 860825928))))
(.cutA (.leaf 541028866 531278400 422182773 858684471)
(.leaf 559715795 539757484 411769047 854961642)))
(.cutP (.cutA (.leaf 539059217 575049481 467612277 837378485)
(.leaf 558837389 584045068 456621110 833550036))
(.leaf 536372121 596714400 487698911 805015195)))

lemma case202_ok : check case202 ⟨671088640,805306368,0,53687091,402653184,536870912,603979776,805306368⟩ = true := by decide +kernel


def case203 : Cover := (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 482939905 555533631 503901454 836287827)
(.leaf 501060809 566935168 495632018 831026742))
(.leaf 486498273 582543563 533082277 805121852))
(.leaf 505646733 668773040 644409582 786067884))
(.cutK (.cutP (.leaf 502936878 536482051 468992328 834578766)
(.leaf 475661230 535658735 467806435 790733817))
(.leaf 494007536 617533280 570886742 772115305)))
(.cutJ (.cutK (.cutP (.cutA (.leaf 518350218 577469247 487790755 826278907)
(.leaf 534857426 587224567 480333871 821972375))
(.leaf 517494430 601326785 514882789 794099087))
(.leaf 541514838 691026538 631633733 774775898))
(.cutK (.cutP (.leaf 537989677 552420977 444376728 824977436)
(.leaf 507720603 550538358 443555903 781197796))
(.leaf 530642754 635036267 549767584 762329540))))

lemma case203_ok : check case203 ⟨536870912,805306368,53687091,107374182,268435456,536870912,603979776,805306368⟩ = true := by decide +kernel


def case204 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 551963346 496629338 447716049 1024501133)
(.leaf 544759477 525478525 474217830 991727457))
(.cutK (.cutP (.leaf 559545143 481663014 418210589 1026357233)
(.leaf 540526534 477063944 415899345 1001191778))
(.cutP (.leaf 552110781 509857762 443645459 993739083)
(.leaf 533599649 505256994 441058637 968974877))))
(.cutJ (.cutK (.leaf 566248295 509608447 448714214 1022409864)
(.leaf 559041293 538777219 475240429 989406882))
(.cutK (.cutP (.leaf 574733780 493901283 417451361 1024311184)
(.leaf 554825262 488938309 415179043 999129919))
(.cutP (.leaf 567265280 522406893 442856094 991465139)
(.leaf 547876286 517423035 440279577 966684539)))))
(.cutA (.leaf 552176110 512982796 455861331 980632543)
(.leaf 566706604 525229142 456129640 978363156)))

lemma case204_ok : check case204 ⟨805306368,939524096,0,53687091,0,134217728,402653184,503316480⟩ = true := by decide +kernel


def case205 : Cover := (.cutP (.cutA (.cutJ (.leaf 553013777 585927129 529799260 963680713)
(.cutK (.leaf 561416996 557841271 505342413 961817032)
(.leaf 554831853 588792096 533860939 930620496)))
(.cutJ (.leaf 567603761 599794372 530863377 960941095)
(.cutK (.cutP (.leaf 560344317 551792859 469128477 959313619)
(.leaf 541450145 546791998 466225934 934955606))
(.cutP (.leaf 553931409 582049275 496264563 927887125)
(.leaf 535507963 577034029 493014625 903973211)))))
(.cutA (.leaf 538718227 573436127 509690340 917543862)
(.leaf 553216844 586172322 509842826 914816254)))

lemma case205_ok : check case205 ⟨805306368,939524096,0,53687091,0,134217728,503316480,603979776⟩ = true := by decide +kernel


def case206 : Cover := (.cutA (.cutJ (.cutK (.leaf 595176306 486560211 414646499 1028180264)
(.cutP (.leaf 570960098 498271991 408497709 995711621)
(.leaf 551836054 493752727 406465715 970994287)))
(.cutK (.leaf 613465607 476274738 382599740 1029971123)
(.cutP (.cutA (.leaf 576815638 478119072 369782622 992621448)
(.leaf 585753868 483735350 367229243 991602414))
(.leaf 569447184 483965056 375787757 972975123))))
(.cutJ (.cutK (.leaf 612428646 498464937 412913952 1026175170)
(.cutP (.leaf 587296537 509801653 405113914 993479358)
(.leaf 567257569 504909301 403151197 968748606)))
(.cutK (.leaf 631752294 487356570 378699521 1028002930)
(.cutP (.cutA (.cutJ (.leaf 582996037 486922928 360683404 989683785)
(.leaf 592263372 482253097 345967335 990622447))
(.cutJ (.leaf 591235993 492163240 358069726 988731655)
(.leaf 600770316 487352244 342986249 989679288)))
(.leaf 585915698 494375538 370530021 970769354)))))

lemma case206_ok : check case206 ⟨805306368,939524096,0,26843545,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case207 : Cover := (.cutA (.cutJ (.cutK (.leaf 555461637 477502950 409887580 977995114)
(.leaf 548417101 506182909 434955886 946350455))
(.cutK (.leaf 572647350 467343418 378811404 979871968)
(.leaf 565244402 495620861 402758049 948378497)))
(.cutJ (.cutK (.leaf 570839959 488676797 408230905 975962610)
(.leaf 563772531 517619185 433183863 944090179))
(.cutK (.leaf 589008630 477706842 375077972 977881617)
(.leaf 581568643 506225760 398828880 946161068))))

lemma case207_ok : check case207 ⟨805306368,939524096,26843545,53687091,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case208 : Cover := (.cutJ (.cutK (.cutP (.leaf 563662524 526889553 433579965 963929525)
(.leaf 545037480 522383327 431285323 939638483))
(.cutP (.leaf 556899337 556386566 459547536 932863460)
(.leaf 538749625 551897901 456970285 909019436)))
(.cutK (.cutP (.cutA (.leaf 569030129 505938943 393286539 960829853)
(.leaf 577928991 511685965 390632848 959697369))
(.leaf 562276200 512197531 399476630 941756748))
(.cutP (.cutA (.leaf 561802099 534637541 417695693 929751975)
(.leaf 570658122 540501903 414941673 928505209))
(.leaf 555632818 541298663 424044784 911265192))))

lemma case208_ok : check case208 ⟨805306368,872415232,0,26843545,134217728,268435456,503316480,603979776⟩ = true := by decide +kernel


def case209 : Cover := (.cutJ (.cutK (.cutP (.leaf 579935395 538673948 430066794 961468082)
(.leaf 560408188 533777197 427816094 937163707))
(.cutP (.leaf 573101990 568400212 455904824 930171967)
(.leaf 554062980 563503433 453344293 906315083)))
(.cutK (.cutP (.cutA (.leaf 586669326 517274707 388020329 958608745)
(.cutJ (.leaf 583525392 520145422 381012136 956550156)
(.leaf 592856484 515136494 365312972 957561417)))
(.leaf 578676967 522824283 393981761 939321840))
(.cutP (.cutA (.leaf 579354483 546199879 412229888 927307204)
(.leaf 587894730 551737694 409559093 926155085))
(.leaf 571958974 552115047 418310998 908600277))))

lemma case209_ok : check case209 ⟨872415232,939524096,0,26843545,134217728,268435456,503316480,603979776⟩ = true := by decide +kernel


def case210 : Cover := (.cutA (.cutJ (.leaf 557731718 566582628 487965465 919861064)
(.cutK (.leaf 558383581 524783612 427554961 917603924)
(.leaf 552026221 554820620 453202105 887576719)))
(.cutJ (.cutK (.leaf 557222022 547434571 458966459 912945800)
(.leaf 551151367 578109298 485575248 882559072))
(.cutK (.leaf 574660829 535602593 423425656 915157692)
(.leaf 568248202 565826144 448868950 884901219))))

lemma case210_ok : check case210 ⟨805306368,939524096,26843545,53687091,134217728,268435456,503316480,603979776⟩ = true := by decide +kernel


def case211 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 580054287 522031162 449753824 1020477434)
(.leaf 572838018 551487882 476307046 987264412))
(.cutK (.cutP (.leaf 589423433 505582802 416743843 1022419060)
(.leaf 568637557 500265234 414505134 997223778))
(.cutP (.leaf 581914935 534367442 442121176 989364029)
(.leaf 561660827 529010714 439549828 964568969))))
(.cutJ (.cutK (.leaf 593407795 533932005 450829744 1018686362)
(.leaf 586176762 563648329 477412158 985280242))
(.cutK (.cutP (.leaf 603639087 516742031 416081910 1020664004)
(.leaf 581988746 511079634 413872080 995456278))
(.cutP (.leaf 596085327 545777095 441434189 987416632)
(.leaf 574979203 540058163 438863473 962608803)))))
(.cutA (.leaf 580725695 536900302 456434328 976267751)
(.leaf 594261370 548035077 456770164 974326997)))

lemma case211_ok : check case211 ⟨939524096,1073741824,0,53687091,0,134217728,402653184,503316480⟩ = true := by decide +kernel


def case212 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 566142558 581819540 503717305 954754946)
(.leaf 559930849 613012549 531976818 922980435))
(.cutK (.cutP (.leaf 574946153 564008952 468364593 957002336)
(.leaf 555199160 558616668 465436956 932629759))
(.cutP (.leaf 568478942 594497156 495470320 925365473)
(.leaf 549214974 589071646 492163252 901437259))))
(.cutJ (.cutK (.leaf 579458055 594217629 504849257 952577168)
(.leaf 573215868 625626178 533133249 920609398))
(.cutK (.cutP (.leaf 589063623 575646169 467651033 954861723)
(.leaf 568477121 569874092 464693984 930476363))
(.cutP (.leaf 582537132 606338978 494728828 923031673)
(.leaf 562446176 600515850 491360562 899091003)))))
(.cutA (.leaf 567194383 598275070 510037751 912301775)
(.leaf 580679988 609789730 510269121 909976290)))

lemma case212_ok : check case212 ⟨939524096,1073741824,0,53687091,0,134217728,503316480,603979776⟩ = true := by decide +kernel


def case213 : Cover := (.cutJ (.cutK (.cutP (.leaf 611068359 492489281 377887561 1024318989)
(.leaf 589581555 487260498 376279610 999172054))
(.cutP (.leaf 603079568 520749207 401831265 991414558)
(.leaf 582141196 515494200 399934470 966672310)))
(.cutK (.leaf 649416622 497891243 374937084 1026178573)
(.cutP (.cutA (.cutJ (.leaf 599331548 497265017 355496082 987814916)
(.leaf 609126450 492315942 340056158 988770848))
(.cutJ (.leaf 607286086 502233145 352961436 986931591)
(.cutK (.leaf 608836002 483467015 326473967 985851945)
(.leaf 604851251 497149021 337175702 969641011))))
(.leaf 601795930 504233714 365447124 968727524))))

lemma case213_ok : check case213 ⟨939524096,1006632960,0,26843545,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case214 : Cover := (.cutJ (.cutK (.cutP (.leaf 626388874 502672338 374819556 1022595511)
(.leaf 604005690 497106898 373297127 997438770))
(.cutP (.cutA (.leaf 607568798 521778461 391602848 985097221)
(.leaf 615133816 526917964 390155167 984268246))
(.leaf 596513260 525546482 396808219 964746744)))
(.cutK (.leaf 666485357 507914821 371302909 1024482501)
(.cutP (.cutA (.cutJ (.leaf 615102910 507072292 350464795 986079847)
(.cutK (.leaf 616816557 488126609 323701876 985046177)
(.leaf 612810727 501856095 334343578 968789216)))
(.cutJ (.cutK (.leaf 614238286 497911612 337079129 983316196)
(.leaf 610320389 511786921 348005219 966981447))
(.cutK (.leaf 624659723 492667652 320976177 984268246)
(.leaf 620632383 506441567 331558546 967966986))))
(.leaf 617115212 513578528 360528273 966831703))))

lemma case214_ok : check case214 ⟨1006632960,1073741824,0,26843545,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case215 : Cover := (.cutA (.cutJ (.cutK (.leaf 585685342 499305443 406637119 974082577)
(.leaf 578590613 528480631 431478765 942001200))
(.cutK (.leaf 604785154 487540978 371472716 976038622)
(.leaf 597304499 516272973 395034065 944109467)))
(.cutJ (.cutK (.leaf 600023955 509425527 405100488 972338359)
(.leaf 592897994 538807046 429834472 940064616))
(.cutK (.leaf 620004497 496882666 367987107 974326997)
(.cutP (.leaf 595170099 508068292 359112717 942205523)
(.leaf 573738897 502571989 357529960 917654481)))))

lemma case215_ok : check case215 ⟨939524096,1073741824,26843545,53687091,134217728,268435456,402653184,503316480⟩ = true := by decide +kernel


def case216 : Cover := (.cutJ (.cutK (.cutP (.leaf 595649835 549845776 426658652 959193081)
(.leaf 575236171 544570090 424449055 934877408))
(.cutP (.leaf 588741198 579771557 452371015 927686226)
(.leaf 568828795 574479483 449824902 903818597)))
(.cutK (.cutP (.cutA (.cutJ (.leaf 591581990 525349410 378333507 955533580)
(.leaf 601169584 520198800 362259493 956553022))
(.cutJ (.leaf 599496531 530412949 375694990 954554410)
(.cutK (.leaf 601006904 511034695 348102854 953603150)
(.leaf 597298185 525123803 359257071 937742465))))
(.leaf 594485358 532870530 388668222 937069649))
(.cutP (.cutA (.cutJ (.leaf 584372293 554268263 402081944 923968138)
(.leaf 593760051 548906150 385376819 925046198))
(.cutJ (.leaf 592243636 559414919 399339552 922892745)
(.leaf 601877489 553910455 382252222 923978092)))
(.leaf 587688590 562323489 412764940 906137201))))

lemma case216_ok : check case216 ⟨939524096,1006632960,0,26843545,134217728,268435456,503316480,603979776⟩ = true := by decide +kernel


def case217 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 599969370 550759853 415950804 952563020)
(.leaf 607497195 555996692 414449629 951645636))
(.leaf 589548305 554804226 421176480 932758626))
(.cutP (.leaf 603843959 590545658 448937473 925383185)
(.leaf 583074534 584871454 446403969 901506648)))
(.cutK (.cutP (.cutA (.cutJ (.leaf 607272376 535341072 373095565 953610575)
(.cutK (.leaf 608944349 515786126 345210508 952705141)
(.leaf 605212748 529916472 356304373 936798118)))
(.cutJ (.leaf 614912810 540138585 370534268 952700155)
(.cutK (.leaf 616743540 520412940 342365939 951838446)
(.leaf 612988622 534581546 353400128 935886850))))
(.leaf 609729165 542378246 383524762 934980004))
(.cutP (.cutA (.cutJ (.leaf 599975306 564419899 396637301 921856509)
(.cutK (.leaf 601611346 544246717 367626673 921072193)
(.leaf 598135666 558776269 379178688 905531284)))
(.cutJ (.leaf 607570644 569288356 393974203 920857282)
(.cutK (.leaf 609363141 548946981 364662674 920116306)
(.leaf 605862709 563508669 376154919 904530792))))
(.leaf 602849976 571969012 407394903 903853476))))

lemma case217_ok : check case217 ⟨1006632960,1073741824,0,26843545,134217728,268435456,503316480,603979776⟩ = true := by decide +kernel


def case218 : Cover := (.cutA (.cutJ (.cutK (.leaf 572003413 558502995 457145126 910646972)
(.leaf 565888180 589358808 483633150 880050594))
(.cutK (.leaf 590346072 545836221 419436933 912896171)
(.leaf 583874527 576219556 444682629 882429619)))
(.cutJ (.cutK (.leaf 586270294 569010722 455388358 908517411)
(.leaf 580106754 600022907 481759474 877728457))
(.cutK (.cutP (.leaf 588323809 536847555 381828044 910798926)
(.leaf 567419747 531332681 379974983 886707638))
(.leaf 598934013 586046829 440633235 880139154))))

lemma case218_ok : check case218 ⟨939524096,1073741824,26843545,53687091,134217728,268435456,503316480,603979776⟩ = true := by decide +kernel


def case219 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 535564336 514995266 444473452 940179825)
(.leaf 498382996 498361229 419537596 890606892))
(.cutP (.leaf 524337080 575953125 497128057 879385528)
(.leaf 488905988 558721289 469822441 831713459)))
(.cutK (.cutP (.cutA (.leaf 554343124 502365535 438064178 935049276)
(.leaf 569796471 513443983 437029971 932841222))
(.leaf 540374311 508559719 437284132 895448347))
(.cutP (.cutA (.leaf 541362051 563359748 490709652 874325367)
(.leaf 556756943 574855916 489398542 871661715))
(.leaf 529640734 570652762 489800040 837210730))))
(.cutJ (.cutK (.cutP (.leaf 559404895 535157538 441345854 935047292)
(.leaf 518924792 516115807 414219426 885394757))
(.cutP (.leaf 548157485 596669613 493265381 873326680)
(.leaf 509489945 576823285 463438095 825573812)))
(.cutK (.cutP (.cutA (.leaf 584679341 523959737 436043854 930800230)
(.leaf 599020406 533952768 435100245 928907896))
(.leaf 566180633 527640007 434511922 890415343))
(.cutP (.cutA (.leaf 571574542 585734312 488144551 869203449)
(.leaf 585844360 596041236 486941306 866927515))
(.leaf 555374605 590253098 486211392 831254892)))))

lemma case219_ok : check case219 ⟨805306368,1073741824,53687091,107374182,0,268435456,402653184,603979776⟩ = true := by decide +kernel


def case220 : Cover := (.cutK (.cutP (.cutA (.cutJ (.leaf 540552270 649939883 588751887 901582729)
(.cutK (.leaf 548724590 620618350 563209600 900177064)
(.leaf 543060372 653300136 593374611 870512159)))
(.cutJ (.leaf 555085159 664279527 589847888 898385372)
(.cutK (.leaf 564678913 634805996 564413461 897214368)
(.leaf 558958357 667717975 594600856 867321915))))
(.leaf 550256670 658887004 584808092 867906190))
(.cutP (.cutA (.leaf 552680947 724366712 664093997 845354484)
(.cutJ (.leaf 544276365 732066132 652078814 838989546)
(.cutK (.leaf 553643652 701437500 625585322 838233841)
(.leaf 548705335 735940230 657348832 809971387))))
(.leaf 540678568 727114591 646276277 811555289)))

lemma case220_ok : check case220 ⟨805306368,939524096,0,53687091,0,134217728,603979776,805306368⟩ = true := by decide +kernel


def case221 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 550631809 586752603 486397383 902541049)
(.leaf 532934363 582284745 483517926 879164054))
(.cutP (.leaf 544823529 617973992 514123253 872987723)
(.leaf 527556041 613528875 510922510 850096808)))
(.cutK (.cutP (.leaf 567700109 575634476 451821453 904849232)
(.leaf 549478715 571258954 449493633 881527433))
(.cutP (.leaf 561554380 606405771 478441160 875401538)
(.leaf 543777862 602065684 475821318 852567991))))
(.cutJ (.cutK (.cutP (.leaf 566758903 598969930 482625498 899619800)
(.leaf 548185074 594076212 479733688 876230839))
(.cutP (.leaf 560870857 630369571 510223079 869838196)
(.leaf 542739890 625480695 506979112 846936653)))
(.cutK (.cutP (.cutA (.leaf 572552117 575969894 437348452 896747294)
(.leaf 581044519 581596193 434579749 895490316))
(.leaf 565724778 582238341 443520040 878632890))
(.cutP (.cutA (.leaf 566226190 606574402 463376301 866956274)
(.leaf 574668584 612276194 460510421 865594935))
(.leaf 559939541 613181686 469607919 849445448)))))

lemma case221_ok : check case221 ⟨805306368,939524096,0,26843545,134217728,268435456,603979776,704643072⟩ = true := by decide +kernel


def case222 : Cover := (.cutA (.cutJ (.leaf 545474548 630136217 543928029 860090371)
(.cutK (.leaf 546135818 585717442 479696432 858322974)
(.leaf 540678090 617456522 507031938 829866066)))
(.cutJ (.leaf 561074431 642386485 541679715 856955537)
(.cutK (.leaf 562295716 596882078 475156420 855419014)
(.leaf 556770360 628753198 502282776 826735726))))

lemma case222_ok : check case222 ⟨805306368,939524096,26843545,53687091,134217728,268435456,603979776,704643072⟩ = true := by decide +kernel


def case223 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 539440435 650034076 542715796 844226402)
(.leaf 522581456 645612317 539175342 821839403))
(.leaf 549376067 705353328 611800921 816277183))
(.cutK (.cutP (.leaf 550380924 632101325 503168395 844387135)
(.leaf 535547646 630496137 501483887 823106517))
(.leaf 550678485 675916392 564159027 812629687)))
(.cutJ (.cutK (.cutP (.leaf 555404752 662582837 538688709 840851260)
(.leaf 537695144 657699272 535072428 818455438))
(.leaf 566155229 718798055 609599259 812680268))
(.cutK (.cutP (.leaf 565563827 641888723 495990511 840449130)
(.leaf 550066660 640047846 494322510 819175897))
(.leaf 566533693 686402541 558566123 808651703))))
(.cutA (.cutJ (.leaf 534916566 696993313 603099608 803548233)
(.leaf 540957741 673291790 559284264 802009660))
(.cutJ (.leaf 550394128 709479298 600578210 799969196)
(.leaf 555908108 683282152 553592073 798087732))))

lemma case223_ok : check case223 ⟨805306368,939524096,0,53687091,134217728,268435456,704643072,805306368⟩ = true := by decide +kernel


def case224 : Cover := (.cutK (.cutP (.cutA (.cutJ (.leaf 569091468 677913174 590998654 895442787)
(.cutK (.cutP (.leaf 562477274 625818806 523431579 894483171)
(.leaf 543672968 620361096 519722612 871020575))
(.leaf 574320929 681417282 595883718 864383041)))
(.cutJ (.leaf 582602642 690892020 592197015 892725568)
(.cutK (.cutP (.leaf 576470967 637842372 522660964 891957146)
(.leaf 556852163 631968971 518857332 868482789))
(.cutP (.leaf 570832271 670140561 551437942 861666711)
(.leaf 551663033 664216358 547175700 838679425)))))
(.cutA (.leaf 555509697 662962968 566842873 851414818)
(.leaf 568915632 674762031 566948793 848708762)))
(.cutP (.cutA (.cutJ (.leaf 558193762 746025167 653257761 835639039)
(.cutK (.leaf 568940251 715314048 626889810 835090213)
(.leaf 563932238 749970566 658671877 806626978)))
(.cutJ (.leaf 571607381 759284020 654488943 832548936)
(.cutK (.leaf 583724821 728499096 628244909 832186461)
(.leaf 578642814 763286440 660047583 803539654))))
(.leaf 567730208 751635879 644759784 803770171)))

lemma case224_ok : check case224 ⟨939524096,1073741824,0,53687091,0,134217728,603979776,805306368⟩ = true := by decide +kernel


def case225 : Cover := (.cutJ (.cutK (.cutP (.leaf 582317530 610516113 478966363 896923844)
(.leaf 562883431 605210648 476060458 873525074))
(.cutP (.leaf 576344672 642066204 506439465 866933631)
(.leaf 557366563 636749026 503151105 844023624)))
(.cutK (.cutP (.cutA (.leaf 589383262 587061244 431851835 894280936)
(.cutJ (.leaf 585490897 589232390 423901253 891977570)
(.leaf 594928304 583503406 406169977 893116431)))
(.leaf 581370061 592583268 437740454 875959543))
(.cutP (.cutA (.leaf 582956258 617809965 457686258 864285601)
(.leaf 591092781 623182169 454902661 863025271))
(.leaf 575496111 623637761 463594666 846563589))))

lemma case225_ok : check case225 ⟨939524096,1006632960,0,26843545,134217728,268435456,603979776,704643072⟩ = true := by decide +kernel


def case226 : Cover := (.cutJ (.cutK (.cutP (.leaf 597335304 621439443 475410927 894427718)
(.leaf 577057520 615736640 472489667 871021009))
(.cutP (.leaf 591273239 653115400 502762939 864246111)
(.leaf 571464794 647385616 499429491 841329506)))
(.cutK (.cutP (.cutA (.cutJ (.leaf 593175858 594302208 421096565 890849100)
(.leaf 602849038 588430036 402975858 891994284))
(.cutJ (.leaf 600723573 599229802 418332014 889761275)
(.cutK (.leaf 602483037 578265861 387877984 889134150)
(.leaf 599219943 593217641 399832759 873930069))))
(.leaf 596443432 602341811 432142714 873482531))
(.cutP (.cutA (.cutJ (.leaf 586839946 624978623 446476279 860617636)
(.leaf 590785015 613037461 425347263 859761024))
(.cutJ (.leaf 594338078 629953764 443611051 859441891)
(.leaf 597692991 617014822 421790249 858340208)))
(.leaf 590477048 633485030 457768943 843895135))))

lemma case226_ok : check case226 ⟨1006632960,1073741824,0,26843545,134217728,268435456,603979776,704643072⟩ = true := by decide +kernel


def case227 : Cover := (.cutA (.cutJ (.leaf 576097522 653952350 539514971 854067338)
(.cutK (.leaf 577856258 607408907 470769491 852738342)
(.leaf 572259503 639387548 497692916 823848155)))
(.cutJ (.cutK (.leaf 574375063 631827236 508942435 847727168)
(.leaf 569044765 664404916 536929231 818540282))
(.cutK (.leaf 592846768 617346941 466525268 850255808)
(.leaf 587175400 649411594 493251509 821175776))))

lemma case227_ok : check case227 ⟨939524096,1073741824,26843545,53687091,134217728,268435456,603979776,704643072⟩ = true := by decide +kernel


def case228 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 570790481 674406011 534781940 837740779)
(.leaf 552246811 669077485 531089247 815338262))
(.cutP (.leaf 564547054 706329487 563455945 808947308)
(.leaf 547494911 702176614 559864441 787489897)))
(.cutK (.cutP (.leaf 580143987 651011461 489085454 836835406)
(.leaf 563996908 648946766 487431584 815568737))
(.cutP (.leaf 565600902 673619518 512699850 805000861)
(.leaf 549925378 671583513 510589493 784181615))))
(.cutJ (.cutK (.cutP (.leaf 585626573 685558293 530985595 834864553)
(.leaf 566265876 679801820 527216372 812457166))
(.cutP (.leaf 577916083 716058867 558914335 805395245)
(.leaf 561432266 712966565 555840380 784425900)))
(.cutK (.cutP (.leaf 594156244 659527468 482431186 833507345)
(.leaf 577373203 657250504 480789773 812246537))
(.cutP (.leaf 579475855 682174555 505984988 801638245)
(.leaf 563175994 679913258 503860221 780826861)))))
(.cutA (.cutJ (.leaf 565287033 721233637 598149280 796676225)
(.leaf 570252805 692602892 548115717 794488344))
(.cutJ (.leaf 579627207 732314887 595804185 793636038)
(.leaf 584027675 701313496 542837711 791173126))))

lemma case228_ok : check case228 ⟨939524096,1073741824,0,53687091,134217728,268435456,704643072,805306368⟩ = true := by decide +kernel


def case229 : Cover := (.cutA (.cutJ (.cutK (.leaf 541396673 666638449 583737389 821772210)
(.leaf 532576226 736370430 644882737 767506437))
(.cutK (.cutP (.cutA (.leaf 530221593 627770081 546453106 816759513)
(.leaf 545524873 639567926 544832830 813643928))
(.leaf 520531535 636034981 545272073 782216060))
(.cutP (.leaf 547889739 722832680 636922578 773732956)
(.leaf 512807288 704487298 603614919 730605316))))
(.cutJ (.cutK (.leaf 567429905 688094369 580123155 814805970)
(.leaf 558513717 757969730 640508054 759670637))
(.cutK (.cutP (.cutA (.leaf 560244157 650697776 543279578 810772769)
(.leaf 574409961 661212133 541786140 808118121))
(.leaf 546130971 655934858 540788301 775359100))
(.cutP (.leaf 576493747 744461790 631551430 766037965)
(.leaf 538228097 724478131 598168148 722889261)))))

lemma case229_ok : check case229 ⟨805306368,1073741824,53687091,107374182,0,268435456,603979776,805306368⟩ = true := by decide +kernel


def case230 : Cover := (.cutA (.cutJ (.cutK (.leaf 631058604 467473882 354120689 1031730671)
(.cutP (.cutA (.leaf 593663574 469642509 342343286 994433200)
(.leaf 603112436 474981732 339035190 993433509))
(.leaf 586443983 475608775 348482976 974918503)))
(.cutK (.leaf 647978451 459918596 328724025 1033459737)
(.cutP (.leaf 623538568 472825496 324960707 1001406011)
(.leaf 602841664 468455612 324095573 976825503))))
(.cutJ (.cutK (.leaf 650279515 477946319 348561502 1029795529)
(.cutP (.cutA (.leaf 612389400 480177436 335790440 992471323)
(.leaf 621498045 485234819 332607138 991544494))
(.cutA (.leaf 591167171 475285042 334083748 967841748)
(.leaf 599794766 480164558 330972323 966911613))))
(.cutK (.leaf 668041174 469944882 321907173 1031553990)
(.cutP (.leaf 642813284 482658719 316962853 999271714)
(.leaf 621132543 477926137 316250627 974686340)))))

lemma case230_ok : check case230 ⟨805306368,939524096,0,26843545,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case231 : Cover := (.cutA (.cutJ (.cutK (.leaf 589223462 458640158 351144257 981716441)
(.cutP (.leaf 566649931 471206322 347144274 950368425)
(.leaf 547271059 466806891 345650799 925897894)))
(.cutK (.leaf 605206673 451161092 326428006 983529382)
(.cutP (.leaf 582567300 464095664 323084974 952321331)
(.leaf 562711344 459743157 321926800 927897652))))
(.cutJ (.cutK (.leaf 606480173 468400976 345813769 979764292)
(.cutP (.leaf 583140467 480712315 340544108 948189292)
(.leaf 562862942 475960506 339183554 923708866)))
(.cutK (.leaf 623277201 460478786 319880164 981611680)
(.cutP (.leaf 599907795 473210007 315391796 950176184)
(.leaf 579134263 468507593 314384017 925745436)))))

lemma case231_ok : check case231 ⟨805306368,939524096,26843545,53687091,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case232 : Cover := (.cutK (.cutP (.cutA (.cutJ (.leaf 575373078 494851646 361094704 961802326)
(.cutK (.leaf 575559069 477280630 337213649 960520174)
(.leaf 571784631 490946299 348145799 944982446)))
(.cutJ (.leaf 584416127 500229220 357522296 960679720)
(.cutK (.leaf 584748936 482493052 333412321 959455362)
(.leaf 580950452 496214674 344263032 943860504))))
(.leaf 578930006 503505946 371099965 943831822))
(.cutP (.cutA (.cutJ (.leaf 567967145 522992726 384174495 930782330)
(.leaf 576038106 518921578 370699993 931801796))
(.cutJ (.leaf 576962968 528474584 380455972 929545290)
(.cutK (.leaf 577289374 510147595 355343096 928444848)
(.leaf 573760819 524291430 366654046 913211988))))
(.leaf 571957441 532255613 394604857 913461971)))

lemma case232_ok : check case232 ⟨805306368,872415232,0,26843545,268435456,335544320,503316480,603979776⟩ = true := by decide +kernel


def case233 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 583566750 473738213 325219393 961451585)
(.leaf 579711033 487330822 335895896 945943210))
(.cutK (.leaf 591439343 470456639 313869243 962374193)
(.leaf 585654892 482170647 323508278 946106467)))
(.cutJ (.cutK (.leaf 592996132 478859769 321157152 960395689)
(.leaf 589114804 492507359 331744400 944830077))
(.cutK (.leaf 601097739 475502328 309582554 961326684)
(.cutP (.leaf 586776448 478967229 306396787 944580172)
(.leaf 577776023 477723506 306227637 933044423)))))
(.cutA (.leaf 581291982 485072300 337529754 940520216)
(.cutJ (.leaf 580875659 487861372 330164192 938445296)
(.leaf 588189529 483828006 318234501 939149292))))
(.cutP (.cutA (.cutJ (.leaf 579436824 510611977 355928096 930887039)
(.leaf 579343407 499298469 340422706 928528899))
(.cutJ (.cutK (.leaf 585002229 505995522 342402356 929288575)
(.leaf 576212671 514847181 351199134 911917491))
(.leaf 587926047 503380455 335508726 926991173)))
(.cutA (.leaf 569274624 508434888 357434697 908108945)
(.leaf 577559019 512566564 352876133 906511863))))

lemma case233_ok : check case233 ⟨805306368,872415232,0,26843545,335544320,402653184,503316480,603979776⟩ = true := by decide +kernel


def case234 : Cover := (.cutK (.cutP (.cutA (.cutJ (.leaf 593293492 505456642 354017856 959600145)
(.cutK (.leaf 593770528 487562827 329690647 958430680)
(.leaf 589947533 501336602 340461050 942781063)))
(.cutJ (.cutK (.leaf 593752281 496633951 339600190 956477474)
(.leaf 589994098 510539564 350579429 940745635))
(.cutK (.leaf 602627393 492495276 326046207 957443820)
(.leaf 598779443 506317612 336737408 941741665))))
(.cutA (.leaf 583473415 502982665 355949041 936384659)
(.leaf 592059378 507963139 352694671 935350339)))
(.cutP (.cutA (.cutJ (.leaf 585792073 533798671 376807231 928356140)
(.cutK (.leaf 586261123 515318238 351460653 927310460)
(.leaf 582706515 529507344 362691074 912022547)))
(.cutJ (.leaf 594458184 538971065 373226274 927212070)
(.cutK (.leaf 595067243 520344405 347657635 926218365)
(.leaf 591486108 534575266 358808588 910877667))))
(.cutA (.leaf 576321026 531521070 378704034 905651022)
(.leaf 584861625 536588875 375305337 904511883))))

lemma case234_ok : check case234 ⟨872415232,939524096,0,26843545,268435456,335544320,503316480,603979776⟩ = true := by decide +kernel


def case235 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 594498443 476509038 304562536 959379108)
(.leaf 584105946 474054209 303955422 947255006))
(.cutP (.leaf 590633874 489998424 314723333 943758607)
(.leaf 580377198 487544508 314061117 931746668)))
(.cutK (.cutP (.leaf 602887969 473235253 293208633 960317671)
(.leaf 592372835 470792517 292682160 948205416))
(.cutP (.leaf 594984151 482795034 301550240 943117984)
(.leaf 585789006 481501432 301426579 931582764))))
(.cutJ (.cutK (.cutP (.leaf 603393480 481252080 300488574 958399592)
(.leaf 592762797 478706935 299924182 946274402))
(.cutP (.leaf 599501108 494787868 310556089 942726403)
(.leaf 589008096 492242109 309935158 930713501)))
(.cutK (.cutP (.leaf 612003446 477915795 288955823 959344966)
(.leaf 601247998 475382868 288473208 947231988))
(.cutP (.leaf 603022277 486497459 296834874 941715938)
(.leaf 593634924 485154930 296755616 930181205)))))

lemma case235_ok : check case235 ⟨872415232,939524096,0,13421772,335544320,402653184,503316480,553648128⟩ = true := by decide +kernel


def case236 : Cover := (.cutA (.cutJ (.leaf 589751455 492709625 326183867 937379363)
(.leaf 596312706 487652135 313645899 937699269))
(.cutJ (.leaf 598457243 497423179 322292826 936352923)
(.cutK (.leaf 598287896 480132775 300119251 935140588)
(.leaf 591976302 491281736 309114908 918679479))))

lemma case236_ok : check case236 ⟨872415232,939524096,13421772,26843545,335544320,402653184,503316480,553648128⟩ = true := by decide +kernel


def case237 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 593195685 510074420 337839428 927757638)
(.leaf 584354712 518939176 346588174 910375496))
(.leaf 596331244 507326478 330723880 925517986))
(.cutJ (.cutK (.cutP (.leaf 593379668 506173327 319910273 926290026)
(.leaf 584279101 504874093 319724693 914885386))
(.leaf 592330981 522894601 342090667 908897235))
(.cutK (.leaf 601556501 502447348 317665065 924105347)
(.leaf 592522386 511142869 326063148 906696616))))
(.cutA (.leaf 585668310 516557169 348431173 904982201)
(.leaf 593607442 520413317 344095374 903515767)))

lemma case237_ok : check case237 ⟨872415232,939524096,0,26843545,335544320,402653184,553648128,603979776⟩ = true := by decide +kernel


def case238 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 559651002 499134568 369563168 919728771)
(.leaf 540778001 494768947 367877810 895719959))
(.leaf 567656162 545057565 422372907 889826091))
(.cutK (.cutP (.leaf 575263957 491748618 344514925 921811015)
(.leaf 555924753 487435868 343188622 897852121))
(.cutP (.leaf 564919297 516631697 365133099 890444183)
(.leaf 548319590 514629373 364665403 867949029))))
(.cutJ (.cutK (.cutP (.leaf 576072747 508828033 362637590 917320481)
(.leaf 556312654 504095028 361070329 893302357))
(.cutP (.leaf 569516411 537775496 385595797 887187795)
(.leaf 550250691 533068093 383801906 863652650)))
(.cutK (.cutP (.leaf 592525406 501042872 336436671 919435818)
(.leaf 572280241 496366246 335248946 895470693))
(.cutP (.leaf 580213032 524181405 355898804 887123217)
(.leaf 562906395 521976789 355573216 864632881)))))

lemma case238_ok : check case238 ⟨805306368,939524096,26843545,53687091,268435456,402653184,503316480,603979776⟩ = true := by decide +kernel


def case239 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 664250851 453416334 305999984 1035159123)
(.cutP (.leaf 637892771 464847420 302046506 1002440984)
(.leaf 618658488 462321207 302240500 978697157)))
(.leaf 679980309 457831175 298257357 1034421963))
(.cutJ (.cutK (.leaf 685070722 463122373 298242331 1033279294)
(.cutP (.leaf 655636523 472183866 292341287 999449714)
(.leaf 635830965 469694299 292808612 975812227)))
(.leaf 699316176 465061213 288723080 1031719718)))
(.cutA (.cutJ (.cutK (.leaf 620616396 444718764 304275100 985311613)
(.cutP (.leaf 597939791 457995308 301505262 954238261)
(.leaf 577641320 453680883 300629657 929860777)))
(.leaf 639772696 453265522 298451969 986276793))
(.cutJ (.cutK (.leaf 639425252 453716745 296810757 983424783)
(.cutP (.leaf 616054834 466834608 293001192 952123019)
(.leaf 594824561 462171417 292286078 927741227)))
(.leaf 657431156 460091406 289235981 983578628))))

lemma case239_ok : check case239 ⟨805306368,939524096,0,53687091,402653184,536870912,402653184,503316480⟩ = true := by decide +kernel


def case240 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 594970116 463365825 301380358 961500423)
(.leaf 585494087 471469613 309251549 943707878))
(.leaf 597529325 461010729 295641783 959060745))
(.cutJ (.cutK (.leaf 603734165 467276651 296501096 960046605)
(.leaf 594197610 475392958 304311842 942242748))
(.leaf 606501786 464814481 290599630 957668496)))
(.cutA (.leaf 586477335 469104455 310781532 938202366)
(.leaf 595119835 472925370 306001896 936749678)))
(.cutP (.cutA (.leaf 585869011 488257444 327748739 926112323)
(.leaf 594795132 492202277 322760608 924636143))
(.leaf 580792015 495853428 334515049 908103125)))
(.cutK (.cutP (.leaf 616844502 460059928 290624151 961368156)
(.leaf 597942165 457673614 290742301 937896615))
(.cutP (.leaf 597172494 476369644 306273852 925978025)
(.leaf 578857011 474054282 306173622 902864711))))

lemma case240_ok : check case240 ⟨805306368,872415232,0,26843545,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case241 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 612315170 471061760 291762238 958653486)
(.leaf 602720283 479189522 299512419 940838745))
(.leaf 615285725 468498202 285707594 956333974))
(.cutJ (.cutK (.leaf 620718146 474726924 287157954 957317334)
(.cutP (.leaf 603376962 475630460 282739566 939492110)
(.leaf 593852789 474252682 282689101 927917508)))
(.leaf 623886243 472067422 280959404 955053653)))
(.cutA (.cutJ (.leaf 596291144 476621285 299191649 935357601)
(.leaf 596042556 465856518 285436767 932955546))
(.cutJ (.leaf 604371493 480198030 294612849 934022410)
(.leaf 604243551 469324798 280775787 931676314))))
(.cutP (.cutA (.cutJ (.leaf 596291250 496018300 315632426 923221504)
(.leaf 596025244 484987969 301265461 920865958))
(.cutJ (.leaf 604651909 499711517 310844960 921864626)
(.leaf 604506147 488571880 296383694 919565639)))
(.leaf 597277295 503046516 324467648 905021177)))

lemma case241_ok : check case241 ⟨872415232,939524096,0,26843545,402653184,469762048,503316480,603979776⟩ = true := by decide +kernel


def case242 : Cover := (.cutK (.cutP (.leaf 634806342 467007841 280310868 958574731)
(.leaf 615078058 464407971 280594824 935106334))
(.cutP (.cutA (.leaf 602381140 474211084 289541196 918448995)
(.leaf 611148710 477697805 284647208 917206038))
(.leaf 595744633 480799215 295724684 900032299)))

lemma case242_ok : check case242 ⟨872415232,939524096,0,26843545,469762048,536870912,503316480,603979776⟩ = true := by decide +kernel


def case243 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 581353840 476599313 318000259 919880648)
(.leaf 563723181 474386797 317862205 896833615))
(.leaf 577209442 509256258 360019673 885297366))
(.cutK (.cutP (.leaf 579439008 455298067 290753831 914545702)
(.leaf 561330231 452931716 290656930 891320975))
(.leaf 574440289 486517919 329879078 879884733)))
(.cutJ (.cutK (.cutP (.leaf 597288424 483567976 308373177 916847120)
(.leaf 578912848 481156548 308397730 893804066))
(.leaf 593567114 516596703 350809239 882219822))
(.cutK (.cutP (.leaf 595778421 461823083 280773187 911759174)
(.leaf 576901897 459251371 280843872 888538864))
(.leaf 591138066 493354408 320115307 877057113))))

lemma case243_ok : check case243 ⟨805306368,939524096,26843545,53687091,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case244 : Cover := (.cutJ (.cutK (.leaf 668816797 487895172 343222710 1027999101)
(.cutP (.cutA (.leaf 630441912 490158834 329483479 990651034)
(.cutJ (.leaf 627170036 492504133 322441096 988847635)
(.leaf 636794392 488256748 308670418 989789105)))
(.cutA (.leaf 608263275 484913194 327919443 966015295)
(.leaf 616576249 489535720 324923425 965150925))))
(.cutK (.leaf 687357310 479473988 315400618 1029781811)
(.cutP (.cutA (.leaf 648489238 482133661 302897783 992490154)
(.leaf 657678446 486755804 299356904 991639896))
(.leaf 638724780 486896561 308765831 972700137))))

lemma case244_ok : check case244 ⟨939524096,1006632960,0,26843545,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case245 : Cover := (.cutJ (.cutK (.leaf 686699356 497355757 338090019 1026326515)
(.cutP (.cutA (.cutJ (.leaf 635469050 497101804 319326712 988009520)
(.leaf 645314591 492764474 305319933 988957001))
(.cutJ (.cutK (.leaf 634843754 487897935 306017321 985208794)
(.cutP (.leaf 621815297 493544151 301940729 968940135)
(.leaf 610400564 490629456 301405441 956675956)))
(.leaf 653680983 497156666 302036991 988153138)))
(.cutA (.leaf 624737185 494036684 321982666 964316771)
(.cutJ (.leaf 620425156 495826188 314972488 962531570)
(.leaf 630199341 491431586 300957044 963511225)))))
(.cutK (.leaf 705958605 488539651 309183370 1028129025)
(.cutP (.cutA (.leaf 666695567 491259981 295893217 990818292)
(.leaf 675544303 495650282 292504333 990023839))
(.cutA (.leaf 643070230 485726790 294882264 966229516)
(.leaf 651456658 489949832 291568082 965434758)))))

lemma case245_ok : check case245 ⟨1006632960,1073741824,0,26843545,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case246 : Cover := (.cutA (.cutJ (.cutK (.leaf 623097759 477655438 340692896 977954342)
(.cutP (.leaf 599010664 489701278 334205430 946170480)
(.leaf 577856169 484607370 332974154 921682003)))
(.cutK (.leaf 640652575 469315738 313629476 979830994)
(.cutP (.leaf 616574758 481833932 308053176 948185840)
(.leaf 594908358 476791514 307190577 923749836))))
(.cutJ (.cutK (.leaf 639105818 486439620 335768264 976271287)
(.cutP (.leaf 614289800 498211353 328112146 944294567)
(.leaf 592280223 492785814 327006825 919799643)))
(.cutK (.leaf 657364998 477706486 307655920 978172722)
(.cutP (.leaf 632599634 490003756 301045553 946333642)
(.leaf 610065197 484631441 300323267 921893958)))))

lemma case246_ok : check case246 ⟨939524096,1073741824,26843545,53687091,268435456,402653184,402653184,503316480⟩ = true := by decide +kernel


def case247 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 602217908 501531489 336296184 955519110)
(.leaf 598435961 515483363 347205151 939736957))
(.cutK (.cutP (.leaf 603121233 489572501 308970855 956492647)
(.leaf 592387937 486924405 308356775 944353931))
(.cutP (.leaf 599290271 503224388 319228257 940740041)
(.leaf 588695113 500573216 318552222 928713315))))
(.cutJ (.cutK (.leaf 610532418 506298294 333053672 954595111)
(.leaf 606726263 520293159 343893242 938764621))
(.cutK (.cutP (.leaf 611471047 494136584 305269179 955575186)
(.leaf 600507640 491400568 304694995 943435460))
(.cutP (.leaf 607612976 507829074 315442722 939774089)
(.leaf 596789579 505088558 314805060 927746474)))))
(.cutA (.leaf 600485504 512805916 349500730 934353995)
(.leaf 608755386 517516135 346365494 933393511)))

lemma case247_ok : check case247 ⟨939524096,1006632960,0,26843545,268435456,335544320,503316480,553648128⟩ = true := by decide +kernel


def case248 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 594787432 529638880 358342999 924134781)
(.leaf 591267697 543997547 369711201 908716388))
(.cutK (.leaf 603711290 525231547 343931693 925166152)
(.leaf 599581810 538973757 354789914 909573083)))
(.cutJ (.cutK (.leaf 603052725 534488426 354961567 923114012)
(.leaf 599507270 548883612 366260195 907647154))
(.cutK (.cutP (.leaf 603889850 521718630 325843681 924151594)
(.leaf 593203563 518974692 325139340 912238717))
(.leaf 607105728 542818430 350690441 908161426))))
(.cutA (.leaf 593241600 541512336 371968901 903414974)
(.leaf 601464588 546296965 368692963 902357918)))

lemma case248_ok : check case248 ⟨939524096,1006632960,0,26843545,268435456,335544320,553648128,603979776⟩ = true := by decide +kernel


def case249 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 612123200 485868290 296507090 957455061)
(.leaf 601257319 483234091 295984681 945329014))
(.cutP (.leaf 608202626 499447173 306482711 941731252)
(.leaf 597476274 496810923 305902388 929717624)))
(.cutK (.cutP (.leaf 620381915 481926563 284598353 958188771)
(.leaf 609954108 479850936 284367279 946293073))
(.cutP (.leaf 610895563 490080237 292245540 940370389)
(.leaf 601318507 488689722 292209642 928836104))))
(.cutJ (.cutK (.cutP (.cutA (.leaf 614588341 485535810 289715269 954145695)
(.leaf 618852773 487773594 287837491 953724103))
(.leaf 609593083 487640339 292134051 944416900))
(.cutP (.cutA (.leaf 610616253 499062646 299508501 938340760)
(.leaf 614866277 501320452 297586919 937895933))
(.leaf 605785324 501255781 301959912 928756972)))
(.cutK (.cutP (.leaf 628145269 485385833 280190445 956906438)
(.leaf 618225819 483940276 280262924 945283872))
(.cutP (.leaf 618608607 493548766 287777375 939077982)
(.leaf 608844341 492111192 287783834 927544110)))))

lemma case249_ok : check case249 ⟨939524096,1006632960,0,13421772,335544320,402653184,503316480,553648128⟩ = true := by decide +kernel


def case250 : Cover := (.cutA (.cutJ (.leaf 606996875 502007202 318488265 935363744)
(.cutK (.leaf 606934564 484608103 296215760 934201028)
(.leaf 599643506 494858359 304765275 917334900)))
(.cutJ (.cutK (.leaf 606720400 492564299 304576892 932311377)
(.leaf 603012192 506390707 314695868 916765773))
(.cutK (.leaf 615416166 488964981 292405366 933294303)
(.leaf 607152582 498320609 300528899 916043390))))

lemma case250_ok : check case250 ⟨939524096,1006632960,13421772,26843545,335544320,402653184,503316480,553648128⟩ = true := by decide +kernel


def case251 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 601061444 509888554 315383117 924881878)
(.leaf 591776543 508541325 315238793 913477742))
(.leaf 600146097 526719710 337702339 907478825))
(.cutK (.leaf 609552576 506131106 313179300 922749590)
(.leaf 600466857 514835588 321521798 905330914)))
(.cutJ (.cutK (.cutP (.leaf 608587751 513482438 310967582 923529645)
(.leaf 599120837 512088229 310863675 912125973))
(.leaf 607804544 530420392 333419167 906116696))
(.cutK (.cutP (.leaf 609309296 501897262 295566705 921447339)
(.leaf 599698061 500468099 295503886 910004992))
(.leaf 608251608 518410241 317095363 904019072))))
(.cutA (.leaf 601381224 524141234 339864568 902108710)
(.leaf 608994317 527746779 335734827 900757485)))

lemma case251_ok : check case251 ⟨939524096,1006632960,0,26843545,335544320,402653184,553648128,603979776⟩ = true := by decide +kernel


def case252 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 610031729 502792015 315382643 953703600)
(.leaf 598984524 499953204 314742450 941549562))
(.leaf 614868361 524973828 340641992 937826634))
(.cutK (.cutP (.leaf 619669137 498579758 301643631 954689606)
(.leaf 608478450 495757155 301108762 942549073))
(.cutP (.leaf 615783558 512309840 311734446 938841864)
(.leaf 604734762 509481397 311134632 926813566))))
(.cutJ (.cutK (.cutP (.leaf 617863995 507198644 312038465 952842836)
(.leaf 606594425 504274392 311435304 940687811))
(.cutP (.leaf 614049273 521046721 322361491 936921147)
(.leaf 602921933 518114012 321687014 924878000)))
(.cutK (.cutP (.cutA (.leaf 621909668 498239356 295267832 951540884)
(.leaf 625917027 500393515 293551394 951144528))
(.leaf 616303729 499998511 297595907 941693057))
(.cutP (.leaf 623805385 516671179 308101230 937941560)
(.leaf 612534047 513756234 307538747 925912774)))))

lemma case252_ok : check case252 ⟨1006632960,1073741824,0,13421772,268435456,335544320,503316480,553648128⟩ = true := by decide +kernel


def case253 : Cover := (.cutA (.cutJ (.leaf 605040096 519362299 338994786 931431669)
(.leaf 614414217 514889267 324598647 932466925))
(.cutJ (.leaf 612699116 523745497 335865345 930531273)
(.cutK (.leaf 613557437 505129984 310908943 929572650)
(.leaf 609889571 519100993 321154587 913906496))))

lemma case253_ok : check case253 ⟨1006632960,1073741824,13421772,26843545,268435456,335544320,503316480,553648128⟩ = true := by decide +kernel


def case254 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 611169386 539205790 351641636 922129469)
(.leaf 607597781 553634488 362871512 906616042))
(.cutK (.cutP (.leaf 612032176 526233744 322052342 923172628)
(.leaf 601122390 523400560 321384264 911259211))
(.cutP (.leaf 606041372 537959806 331692146 906805002)
(.leaf 596693817 536559595 331494518 895533904))))
(.cutJ (.cutK (.cutP (.leaf 610366558 535088291 332912081 921179195)
(.leaf 599378512 532148155 332162813 909250616))
(.leaf 615542582 558255154 359543492 905620979))
(.cutK (.cutP (.leaf 620025363 530626617 318337150 922227339)
(.leaf 608894949 527705699 317704877 910313579))
(.cutP (.leaf 613089983 541457860 327570899 905500624)
(.leaf 603570147 540012711 327409484 894229985)))))
(.cutA (.cutJ (.leaf 597880650 548006379 360918020 900246740)
(.leaf 607071377 543358143 345918315 901338515))
(.cutJ (.leaf 605494201 552448726 357644885 899257407)
(.leaf 614532141 547348908 342255161 900222958))))

lemma case254_ok : check case254 ⟨1006632960,1073741824,0,26843545,268435456,335544320,553648128,603979776⟩ = true := by decide +kernel


def case255 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 623077798 489981989 285980394 953309713)
(.cutJ (.leaf 621382315 490893891 282308289 952424673)
(.leaf 626079493 489085771 276250944 952902334)))
(.leaf 617773606 491930110 288369543 943536263))
(.cutP (.cutA (.leaf 619076807 503548123 295686331 937458743)
(.cutJ (.leaf 617411168 504427447 291907923 936537463)
(.leaf 619401536 499975795 284768835 936052455)))
(.leaf 613938785 505581276 298104952 927829632)))
(.cutK (.cutP (.leaf 635751217 488736805 275899048 955673799)
(.leaf 625645333 487245995 276013717 944051517))
(.cutP (.cutA (.leaf 620543893 492592487 280777702 935635674)
(.leaf 624306990 494269330 278678538 935052492))
(.leaf 616216868 495424416 283473634 926302132))))

lemma case255_ok : check case255 ⟨1006632960,1040187392,0,13421772,335544320,402653184,503316480,553648128⟩ = true := by decide +kernel


def case256 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.leaf 625455055 493027416 280472099 952022859)
(.leaf 630204067 491206424 274380787 952501778))
(.cutJ (.leaf 629490567 495133272 278656035 951627759)
(.cutK (.leaf 629916814 486603772 267932082 951121438)
(.leaf 627898916 493299760 272531928 943150076))))
(.leaf 625802357 496107624 284688520 942685432))
(.cutP (.cutA (.cutJ (.leaf 621469532 506578351 290028146 936113732)
(.leaf 623040378 501651595 282700174 935469196))
(.cutJ (.leaf 625490583 508700908 288168810 935697116)
(.leaf 626643080 503301188 280657203 934896957)))
(.leaf 621940146 509791779 294334846 926933829)))
(.cutK (.cutP (.cutA (.leaf 637647426 487777723 269201415 952345008)
(.leaf 641359093 489398919 267184854 951788141))
(.leaf 632914336 490449032 271875625 942865990))
(.cutP (.cutA (.leaf 628032335 495920062 276606225 934480401)
(.cutJ (.leaf 627265679 497545254 273221037 933919087)
(.leaf 627818497 491880472 266011100 932928239)))
(.leaf 623440394 498634178 279274730 925107313))))

lemma case256_ok : check case256 ⟨1040187392,1073741824,0,13421772,335544320,402653184,503316480,553648128⟩ = true := by decide +kernel


def case257 : Cover := (.cutA (.cutJ (.cutK (.leaf 614849711 496866012 301021508 931430142)
(.leaf 611117562 510727976 311054810 915837972))
(.cutK (.cutP (.leaf 615554946 485652168 276066929 932418645)
(.leaf 604373345 482876025 275654550 920347640))
(.leaf 614507998 501673608 296401478 914801860)))
(.cutJ (.cutK (.leaf 622827589 501054922 297543595 930578899)
(.leaf 619071199 514949751 307492542 914941898))
(.cutK (.cutP (.leaf 622755091 488919447 272010168 931275683)
(.leaf 612151752 486835909 271918982 919501203))
(.leaf 621714086 504922189 292378944 913607458))))

lemma case257_ok : check case257 ⟨1006632960,1073741824,13421772,26843545,335544320,402653184,503316480,553648128⟩ = true := by decide +kernel


def case258 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 615962973 516960398 306659588 922230052)
(.leaf 606316352 515520206 306595291 910826810))
(.leaf 615310669 534002201 329237342 904807554))
(.cutK (.cutP (.leaf 616817578 505264041 291154379 920195481)
(.leaf 607023300 503787808 291132045 908753622))
(.leaf 615880987 521872112 312779611 902757957)))
(.cutJ (.cutK (.cutP (.leaf 623191353 520327549 302455279 920980077)
(.leaf 613367318 518842353 302429810 909577231))
(.cutP (.leaf 614187421 529061505 310651494 903548359)
(.leaf 604515324 527582530 310547009 892240214)))
(.cutK (.cutP (.leaf 624175945 508525685 286854387 918991140)
(.leaf 614201039 507003304 286871652 907549735))
(.leaf 623359215 525226184 308570545 901544677))))
(.cutA (.cutJ (.leaf 608228550 531235471 328782451 899458826)
(.leaf 608652668 519033327 312424935 897346577))
(.cutJ (.leaf 615339909 534612515 324768105 898209718)
(.leaf 615881267 522294072 308288168 896143215))))

lemma case258_ok : check case258 ⟨1006632960,1073741824,0,26843545,335544320,402653184,553648128,603979776⟩ = true := by decide +kernel


def case259 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 591870878 517978655 355983638 915091094)
(.leaf 571245392 512889815 354531804 891065595))
(.cutP (.leaf 585235192 547060929 378622375 884747336)
(.leaf 565116002 541984122 376928493 861205868)))
(.cutK (.cutP (.cutA (.leaf 596081128 499358018 320661516 912301459)
(.leaf 604294268 503718069 317102993 911352246))
(.leaf 587984318 504792631 327673057 893264267))
(.cutP (.leaf 594859531 531226741 347124256 884070268)
(.leaf 576865368 528828681 346935229 861584173))))
(.cutJ (.cutK (.cutP (.leaf 607075053 526627405 349584640 913020985)
(.leaf 585606104 521194419 348245829 888989788))
(.cutP (.leaf 600357055 555822325 371913302 882482812)
(.leaf 579406381 550389092 370318000 858936741)))
(.cutK (.cutP (.cutA (.leaf 612347906 507959486 313621652 910436096)
(.leaf 620245786 512086717 310215118 909551248))
(.leaf 603068847 512754145 320436950 891213787))
(.cutP (.leaf 608896187 537813372 338774356 881254060)
(.leaf 590233633 535230395 338716890 858771717)))))

lemma case259_ok : check case259 ⟨939524096,1073741824,26843545,53687091,268435456,402653184,503316480,603979776⟩ = true := by decide +kernel


def case260 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 705080318 472357769 290884994 1031527885)
(.cutP (.leaf 672633020 479066581 283192011 996697883)
(.leaf 652034308 476386131 283819310 973061878)))
(.leaf 717810964 471870814 279768843 1029231170))
(.cutJ (.cutK (.leaf 724314859 481154081 283898786 1029891434)
(.cutP (.leaf 688923683 485535130 274552775 994157788)
(.leaf 667554954 482670383 275331319 970523008)))
(.leaf 735512136 478296000 271345003 1026931893)))
(.cutA (.cutJ (.cutK (.leaf 657482059 462259741 289730755 981669783)
(.cutP (.leaf 631890960 473719646 284334910 949539714)
(.leaf 611307278 470207155 284380910 925772752)))
(.leaf 674302506 466508438 280578718 981093560))
(.cutJ (.cutK (.leaf 674822166 470380178 283007027 980032726)
(.cutP (.leaf 646671000 479823440 275998717 947002543)
(.leaf 626264177 476992210 276552854 923601693)))
(.leaf 690432917 472552420 272432328 978797258))))

lemma case260_ok : check case260 ⟨939524096,1073741824,0,53687091,402653184,536870912,402653184,503316480⟩ = true := by decide +kernel


def case261 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 628947972 478277575 282682763 956034719)
(.cutP (.leaf 611384637 479106161 278066246 938199393)
(.leaf 601667406 477679350 278059672 926625301)))
(.leaf 632308316 475527338 276349144 953824291))
(.cutJ (.cutK (.leaf 637009397 481718830 278331494 954802478)
(.cutP (.leaf 619228839 482473546 273522841 936957409)
(.leaf 609321174 480998570 273559046 925383792)))
(.leaf 640556790 478882843 271871230 952642900)))
(.cutA (.cutJ (.leaf 612282314 483661093 290160930 932740681)
(.leaf 612271811 472685407 276250264 930447964))
(.cutJ (.cutK (.leaf 616815937 478771484 278329599 931509260)
(.leaf 607368925 486945724 285767157 913842850))
(.leaf 620132141 475943214 271854704 929267514))))
(.cutP (.cutA (.cutJ (.leaf 612841603 503287576 306186656 920562036)
(.leaf 612812942 492044983 291640338 918317000))
(.cutJ (.cutK (.leaf 617733192 498218574 293672339 919310530)
(.leaf 608450560 506751790 301652571 901866442))
(.leaf 620950273 495412285 287029950 917117014)))
(.leaf 613070943 509779938 314969034 902184998)))

lemma case261_ok : check case261 ⟨939524096,1006632960,0,26843545,402653184,469762048,503316480,603979776⟩ = true := by decide +kernel


def case262 : Cover := (.cutK (.cutP (.leaf 652009551 473544990 270627502 956001554)
(.leaf 631480186 470737871 271067091 932535908))
(.cutP (.cutA (.leaf 619732827 481079879 279897824 916012146)
(.leaf 628138299 484361999 275287155 914864466))
(.leaf 611917077 487135513 285900230 897422741)))

lemma case262_ok : check case262 ⟨939524096,1006632960,0,26843545,469762048,536870912,503316480,603979776⟩ = true := by decide +kernel


def case263 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 644907033 485055510 274099263 953617696)
(.cutP (.leaf 626914044 485737434 269104300 935763226)
(.leaf 616818551 484215150 269182208 924190049)))
(.leaf 648636383 482138541 267520381 951506719))
(.cutJ (.cutK (.leaf 652645362 488292163 269981456 952477677)
(.cutP (.leaf 634444594 488902369 264805839 934614128)
(.leaf 624163860 487333618 264924411 923041361)))
(.leaf 656551683 485298775 263291599 950413197)))
(.cutA (.cutJ (.cutK (.leaf 624334481 482014372 274177354 930325235)
(.leaf 614840069 490194763 281553141 912649613))
(.leaf 627829211 479102801 267583910 928132210))
(.cutJ (.cutK (.leaf 631699037 485158890 270137455 929185916)
(.leaf 622158862 493344748 277451817 911501399))
(.leaf 635367560 482168490 263432966 927039507))))

lemma case263_ok : check case263 ⟨1006632960,1073741824,0,26843545,402653184,469762048,503316480,553648128⟩ = true := by decide +kernel


def case264 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 625529334 501570089 289319111 918107157)
(.leaf 616195399 510109160 297238020 900654113))
(.leaf 628922670 498678498 282547370 915962888))
(.cutJ (.cutK (.cutP (.leaf 624889955 497087814 272164509 916949186)
(.leaf 614767592 495526135 272216149 905468023))
(.leaf 623786096 513364400 292938569 899487492))
(.cutK (.leaf 633486410 493480302 270637628 914852035)
(.leaf 623953395 501848059 278187707 897374599))))
(.cutA (.leaf 616532201 507193677 299457266 895178162)
(.leaf 624038773 510353282 295289507 894021277)))

lemma case264_ok : check case264 ⟨1006632960,1073741824,0,26843545,402653184,469762048,553648128,603979776⟩ = true := by decide +kernel


def case265 : Cover := (.cutK (.cutP (.leaf 668494911 479707139 261521141 953623514)
(.leaf 647188948 476698933 262106986 930160288))
(.cutP (.cutA (.cutJ (.leaf 628865562 487548581 268648032 913760359)
(.leaf 628558305 476690769 255485394 911497125))
(.cutJ (.leaf 636778037 490643783 264254427 912697387)
(.leaf 636564567 479721338 251080692 910482806)))
(.leaf 627413026 493099478 276649011 895010675)))

lemma case265_ok : check case265 ⟨1006632960,1073741824,0,26843545,469762048,536870912,503316480,603979776⟩ = true := by decide +kernel


def case266 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 612537775 490090416 299285642 914055699)
(.leaf 593439419 487487659 299464768 891016138))
(.cutP (.leaf 594120819 507218394 315006250 879387530)
(.leaf 575603983 504671762 314940799 856734895)))
(.cutK (.cutP (.leaf 611408591 467950232 271402442 909192064)
(.leaf 591788472 465180009 271631148 885975678))
(.leaf 607118630 499773856 310919489 874451827)))
(.cutJ (.cutK (.cutP (.cutA (.leaf 615341774 487336977 283910608 907160273)
(.leaf 622583051 490398698 279942469 906021900))
(.leaf 607341702 493420017 291020552 888441967))
(.cutP (.leaf 608543069 513338208 306152634 876772225)
(.leaf 589336276 510599929 306228313 854123734)))
(.cutK (.cutP (.leaf 626369478 473714947 262590256 906819383)
(.leaf 606029433 470752839 262968171 883606501))
(.leaf 622421524 505813464 302245254 872043588))))

lemma case266_ok : check case266 ⟨939524096,1073741824,26843545,53687091,402653184,536870912,503316480,603979776⟩ = true := by decide +kernel


def case267 : Cover := (.cutK (.cutP (.cutA (.cutJ (.leaf 566406602 478370116 370579664 937101976)
(.cutK (.leaf 564128929 442426504 323527403 933863612)
(.leaf 557159157 470157984 345065550 903558859)))
(.cutJ (.leaf 582271822 487680535 365206765 934937095)
(.cutK (.leaf 580340587 451061837 317243653 931929822)
(.leaf 573334400 478983169 338427199 901398521))))
(.cutA (.leaf 545609068 474288591 373058240 890002408)
(.leaf 560882570 483225479 368327796 887856145)))
(.cutP (.cutA (.cutJ (.leaf 552805790 537081776 418121990 876650921)
(.leaf 567684512 528801359 391198853 878927363))
(.cutJ (.leaf 568588373 546703233 412134706 874030464)
(.cutK (.leaf 566838680 507745812 360434713 871604634)
(.leaf 560181617 536688208 382962229 842296518))))
(.leaf 561936541 559213543 448897946 842460857)))

lemma case267_ok : check case267 ⟨805306368,939524096,53687091,107374182,268435456,402653184,402653184,603979776⟩ = true := by decide +kernel


def case268 : Cover := (.cutK (.cutP (.cutA (.cutJ (.leaf 596762221 464052829 323056588 941095664)
(.leaf 601127538 448739708 298194855 938538057))
(.cutJ (.leaf 614149055 472591061 315501737 939004278)
(.leaf 617221118 455177324 289299309 935845913)))
(.cutA (.leaf 572947362 459980422 325911363 894116394)
(.leaf 589499655 468130931 318940604 892046571)))
(.cutP (.cutA (.cutJ (.leaf 566120158 505646670 359011336 873922803)
(.leaf 562836514 482572300 328996379 868228264))
(.cutJ (.leaf 581501537 512596534 350086326 870897996)
(.leaf 578537876 489003828 319536787 865451284)))
(.leaf 570001023 523538556 385194839 838060131)))

lemma case268_ok : check case268 ⟨805306368,939524096,53687091,107374182,402653184,536870912,402653184,603979776⟩ = true := by decide +kernel


def case269 : Cover := (.cutK (.cutP (.cutA (.cutJ (.leaf 597512106 496477011 360043591 932933799)
(.cutK (.leaf 595907238 459234017 311245796 930136411)
(.leaf 588862353 487321525 332088432 899396590)))
(.cutJ (.cutK (.leaf 593611617 475603646 332798461 926463918)
(.leaf 586827784 504124236 354435739 895385345))
(.cutK (.leaf 610861090 466978011 305514673 928468343)
(.leaf 603775411 495210618 326029271 897535931))))
(.cutA (.leaf 575526794 491659960 363781792 885869541)
(.leaf 589575082 499631324 359408275 884025211)))
(.cutP (.cutA (.cutJ (.leaf 583740569 555763624 406378145 871609354)
(.cutK (.leaf 582317378 516222094 353746946 869392782)
(.leaf 574095747 543733538 375219992 839252914)))
(.cutJ (.leaf 598295418 564307821 400837910 869365389)
(.cutK (.leaf 597179056 524228880 347351657 867338491)
(.leaf 587416560 550320705 367846398 836445006))))
(.cutA (.leaf 563219494 551884401 410253360 826766567)
(.leaf 577195123 560059330 405300299 824539159))))

lemma case269_ok : check case269 ⟨939524096,1073741824,53687091,107374182,268435456,402653184,402653184,603979776⟩ = true := by decide +kernel


def case270 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 611833961 452258199 287997220 932071824)
(.leaf 604522966 480115703 307833948 901472174))
(.leaf 632580077 461218664 280942596 933366109))
(.cutJ (.cutK (.leaf 627403458 459732920 281536485 930429873)
(.cutP (.leaf 604621332 472519402 276323042 899636592)
(.leaf 582622245 467242204 275616343 875421384)))
(.leaf 647249112 466899173 273078567 931074426)))
(.cutA (.cutJ (.leaf 587066225 471058394 305915588 888019923)
(.leaf 592601248 455985804 280844012 886089540))
(.cutJ (.leaf 601390583 478080604 299358536 886205457)
(.leaf 605912494 461318557 273264935 883804423))))
(.cutP (.cutA (.cutJ (.leaf 596202434 519092823 341638105 868114267)
(.leaf 593537831 495032020 310627582 862892683))
(.cutJ (.leaf 610263350 525177188 333629359 865543829)
(.leaf 607877650 500693618 302223849 860527621)))
(.leaf 597005805 534766984 367069857 831561555)))

lemma case270_ok : check case270 ⟨939524096,1073741824,53687091,107374182,402653184,536870912,402653184,603979776⟩ = true := by decide +kernel


def case271 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 569532989 553174140 411611380 900986011)
(.leaf 577827621 557809112 407439626 899244460))
(.leaf 565481842 561843717 419000170 883833361))
(.cutP (.leaf 565475871 583674869 440460039 872530017)
(.leaf 549680305 581922446 439416465 850683503)))
(.cutK (.cutP (.leaf 581528806 539103834 384456299 901424424)
(.leaf 564732839 537161709 383915908 879023395))
(.cutP (.leaf 564722301 558380755 404046339 867812057)
(.leaf 548448108 556513268 403200614 845814414))))

lemma case271_ok : check case271 ⟨805306368,872415232,0,26843545,268435456,402653184,603979776,704643072⟩ = true := by decide +kernel


def case272 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.leaf 578141608 562283365 400222786 897577289)
(.leaf 578508835 549588283 382033423 895414918))
(.cutJ (.leaf 585855806 566604298 396114140 895979817)
(.leaf 586368487 553725930 377658005 893871491)))
(.leaf 580826958 570353659 410487809 880224172))
(.cutP (.leaf 581358770 592446627 431721847 868870824)
(.leaf 564854898 590470947 430759242 847030034)))
(.cutK (.cutP (.cutA (.leaf 586007215 537269697 367453078 893198904)
(.leaf 594220501 541245485 362949313 891710305))
(.leaf 580563402 544943949 374332824 875653263))
(.cutP (.leaf 581089850 566407297 394146404 864393897)
(.leaf 564078773 564312707 393408723 842402330))))

lemma case272_ok : check case272 ⟨872415232,939524096,0,26843545,268435456,402653184,603979776,704643072⟩ = true := by decide +kernel


def case273 : Cover := (.cutA (.cutJ (.cutK (.leaf 561476026 575575861 447844133 860686589)
(.leaf 548256565 598981502 470229626 829005964))
(.leaf 568189402 572843984 432421690 856775783))
(.cutJ (.cutK (.cutP (.leaf 563435037 567545940 409425417 857818762)
(.leaf 544641053 562869661 407384905 834786227))
(.leaf 563477625 607813550 462831309 825359328))
(.cutK (.leaf 578042116 560343702 403522526 853411066)
(.leaf 561792317 580537042 423388060 820578105))))

lemma case273_ok : check case273 ⟨805306368,939524096,26843545,53687091,268435456,402653184,603979776,704643072⟩ = true := by decide +kernel


def case274 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 549989262 604536141 462105058 839836709)
(.leaf 534678709 602852470 460708876 818414184))
(.leaf 549434049 646526065 519682260 808033021))
(.leaf 568485365 618781649 478846694 835064157))
(.cutJ (.cutK (.cutP (.leaf 565687295 613347561 453245334 836135244)
(.leaf 549681711 611428662 451907805 814720392))
(.leaf 565724334 655910809 512071901 804293459))
(.cutK (.leaf 579716099 605517881 447313857 831605945)
(.leaf 564064790 627294707 469705584 799716940))))
(.cutA (.leaf 551398935 643777183 521666749 797173290)
(.leaf 567511327 652671573 514568352 793488417)))

lemma case274_ok : check case274 ⟨805306368,939524096,0,53687091,268435456,402653184,704643072,805306368⟩ = true := by decide +kernel


def case275 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 580422077 515768698 352253790 896534084)
(.leaf 563145560 513685950 351835005 873972456))
(.leaf 577115997 551217072 399343695 862858478))
(.cutK (.cutP (.leaf 578476270 493461377 322767575 891393831)
(.leaf 560733484 491223233 322427860 868661485))
(.leaf 574339800 527415604 366828213 857650718)))
(.cutJ (.cutK (.cutP (.leaf 597458049 523196727 341804168 893404698)
(.leaf 579405121 520890864 341525601 870847963))
(.leaf 594592718 559039513 389474236 859688121))
(.cutK (.cutP (.leaf 595912857 500436327 311860904 888516465)
(.leaf 577370014 497967882 311671132 865789347))
(.leaf 592151321 534718825 356274175 854735090))))
(.cutA (.cutJ (.leaf 565711755 547650653 397368476 851560967)
(.leaf 562427881 523535369 365081874 846075631))
(.cutJ (.leaf 582163864 555014773 387706405 848442237)
(.leaf 579193879 530366623 354767144 843209535))))

lemma case275_ok : check case275 ⟨805306368,939524096,0,53687091,402653184,536870912,603979776,704643072⟩ = true := by decide +kernel


def case276 : Cover := (.cutP (.cutA (.cutJ (.leaf 566031217 592423855 441252115 830052396)
(.leaf 562780593 567233108 406554436 824782491))
(.cutJ (.leaf 583558146 600245364 430980857 826844328)
(.leaf 580618252 574504464 395483853 821831626)))
(.leaf 570322491 611251995 464569401 796847210))

lemma case276_ok : check case276 ⟨805306368,939524096,0,53687091,402653184,536870912,704643072,805306368⟩ = true := by decide +kernel


def case277 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.leaf 593414507 570778884 392091864 894447749)
(.leaf 594069748 557724209 373379896 892390885))
(.cutJ (.leaf 600822237 574813700 388152867 892977138)
(.leaf 601617113 561589439 369195653 890969333)))
(.leaf 595542094 578286751 402348748 876909517))
(.cutP (.leaf 596606178 600622057 423353840 865510011)
(.leaf 579410238 598433598 422468812 843674274)))
(.cutK (.cutP (.cutA (.leaf 602266976 545088874 358551112 890281932)
(.leaf 610151165 548805908 354254658 888910193))
(.leaf 595740479 552205639 365212270 872554897))
(.cutP (.leaf 596798847 573896895 384709805 861251168)
(.leaf 579068977 571584748 384075747 839265005))))

lemma case277_ok : check case277 ⟨939524096,1006632960,0,26843545,268435456,402653184,603979776,704643072⟩ = true := by decide +kernel


def case278 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 604149207 568259282 374333018 891290146)
(.leaf 596603717 578714948 384294242 874586656))
(.leaf 609014933 565327580 365102026 889603360))
(.cutJ (.cutK (.leaf 611944555 572782083 370888363 890206028)
(.leaf 603621845 582488488 380513258 873219164))
(.leaf 616267417 568944255 361095950 888289762)))
(.cutA (.leaf 598348135 576101464 386717893 869329419)
(.leaf 605349733 579783162 383093586 867972271)))
(.cutP (.cutA (.leaf 600088350 598717565 407965481 857823493)
(.leaf 607350777 602508049 404222591 856447161))
(.leaf 593381687 605863012 414518245 840581140)))
(.cutK (.cutP (.cutA (.cutJ (.leaf 609684489 552402279 346992699 887591777)
(.leaf 610096348 539895073 329887947 885527587))
(.cutJ (.leaf 617062228 555883356 342808318 886323627)
(.leaf 617591295 543258890 325566237 884305625)))
(.leaf 610300497 558993837 356519890 869696608))
(.cutP (.leaf 611884623 580897977 375703054 858351770)
(.leaf 593454016 578377500 375168697 836370438))))

lemma case278_ok : check case278 ⟨1006632960,1073741824,0,26843545,268435456,402653184,603979776,704643072⟩ = true := by decide +kernel


def case279 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 578221606 576058363 401743073 854825638)
(.leaf 559433353 571880469 400171927 832130543))
(.leaf 578075599 616051382 455747949 822009647))
(.cutK (.leaf 593173921 567806186 395385352 850317495)
(.leaf 576753926 588007053 415068649 817447157)))
(.cutJ (.cutK (.cutP (.leaf 591683080 583275160 394046320 851774632)
(.leaf 573647748 580360345 393232073 829669364))
(.leaf 592086112 623748310 448955594 818921945))
(.cutK (.leaf 607685310 574786980 387624120 847463468)
(.leaf 591106906 594989770 407122932 814558322))))

lemma case279_ok : check case279 ⟨939524096,1073741824,26843545,53687091,268435456,402653184,603979776,704643072⟩ = true := by decide +kernel


def case280 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 580760978 621553747 444748015 832735184)
(.leaf 564075984 619410676 443466622 811327187))
(.leaf 581382015 664662559 504767785 800858014))
(.cutK (.leaf 595931980 613454570 438714479 828426013)
(.leaf 580083659 635238821 460964615 796503453)))
(.cutJ (.cutK (.cutP (.leaf 595244749 629208880 436587110 829601028)
(.leaf 577895980 626852338 435359879 808199188))
(.leaf 596440754 672837721 497747649 797690906))
(.cutK (.cutP (.leaf 595326227 601051793 395616781 825491968)
(.leaf 577437416 598577892 394701305 803940472))
(.leaf 595482677 642665563 452596138 793538148))))
(.cutA (.leaf 582959681 660955692 507753124 790103221)
(.cutJ (.leaf 583445602 668685184 493524728 786982446)
(.leaf 581921555 638310954 449124089 782571523))))

lemma case280_ok : check case280 ⟨939524096,1073741824,0,53687091,268435456,402653184,704643072,805306368⟩ = true := by decide +kernel


def case281 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 613797265 530151565 331910520 890524666)
(.leaf 594988786 527630671 331765345 867972270))
(.cutP (.leaf 596044709 548741745 349871263 856770032)
(.leaf 577801817 546282027 349417876 834624058)))
(.cutK (.cutP (.leaf 612629622 506991931 301591260 885865318)
(.leaf 593309617 504300405 301543073 863142876))
(.leaf 609236056 541583231 346308231 852048385)))
(.cutJ (.cutK (.cutP (.cutA (.leaf 617930518 527766352 316336660 883408666)
(.leaf 625704111 531028722 311975259 882233643))
(.leaf 609933237 533947540 322512410 865316723))
(.cutP (.leaf 611514568 555266401 340238561 854075172)
(.leaf 592548641 552590861 339900840 831934327)))
(.cutK (.cutP (.leaf 628663827 513165331 291907716 883414663)
(.leaf 608589347 510257726 291993386 860696420))
(.leaf 625630677 548047707 336884741 849564597))))
(.cutA (.cutJ (.leaf 597922043 561899695 378534515 845571688)
(.leaf 595245796 536774331 345025933 840568492))
(.cutJ (.leaf 613024700 568349295 369816470 842920751)
(.leaf 610622543 542796883 335813789 838126934))))

lemma case281_ok : check case281 ⟨939524096,1073741824,0,53687091,402653184,536870912,603979776,704643072⟩ = true := by decide +kernel


def case282 : Cover := (.cutP (.cutA (.cutJ (.leaf 600382480 607561801 421205630 823891195)
(.leaf 597733963 581332333 385001727 819112161))
(.cutJ (.cutK (.leaf 610114690 593407850 391074176 821163687)
(.leaf 593600801 614419130 411891646 789163216))
(.leaf 614163749 587756594 375064806 816597837)))
(.leaf 601402281 623880059 443752951 789968889))

lemma case282_ok : check case282 ⟨939524096,1073741824,0,53687091,402653184,536870912,704643072,805306368⟩ = true := by decide +kernel


def case283 : Cover := (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 550628942 596278497 473224877 818048099)
(.leaf 565708455 604698794 466432958 814457151))
(.leaf 545621624 617385098 498530021 785020295))
(.cutP (.leaf 546631805 665144920 544564324 765472750)
(.leaf 517070199 663231588 542477105 724293185)))
(.cutK (.cutP (.leaf 569848142 566119870 422515067 817026509)
(.leaf 536765121 563269364 422023287 773298785))
(.leaf 564020377 650106272 530880451 754221540)))
(.cutJ (.cutK (.cutP (.cutA (.leaf 580136890 612545032 459931768 811158640)
(.leaf 593952504 619869777 453698557 808118121))
(.leaf 571239484 631234415 483693444 777410717))
(.cutP (.leaf 574200897 679755729 528970123 757673220)
(.leaf 542211507 676871925 526837771 716554477)))
(.cutK (.cutP (.leaf 598882813 578004943 402946272 810332679)
(.leaf 563162376 574270054 402760124 766647079))
(.cutP (.leaf 566257066 620493564 442912435 747392299)
(.leaf 532532619 617138590 441550696 705602561)))))

lemma case283_ok : check case283 ⟨805306368,1073741824,53687091,107374182,268435456,536870912,603979776,805306368⟩ = true := by decide +kernel


def case284 : Cover := (.cutK (.cutP (.cutA (.cutJ (.leaf 474058548 529327933 490141285 867313927)
(.cutK (.leaf 471666991 473414116 446864409 859652202)
(.leaf 461861222 536255790 502064809 805950892)))
(.cutJ (.leaf 499404078 550666148 481430119 858630368)
(.cutK (.leaf 500428241 495269929 441848842 852438692)
(.leaf 490726903 558817717 495773979 797370862))))
(.cutA (.leaf 442232511 517759771 461978019 776922641)
(.leaf 466245551 535765355 451968637 768304886)))
(.cutP (.cutA (.leaf 483206359 675218422 623763163 767046567)
(.leaf 513992997 698902224 615099825 755992424))
(.leaf 485595995 704553884 626481454 705903774)))

lemma case284_ok : check case284 ⟨536870912,805306368,107374182,214748365,0,268435456,402653184,805306368⟩ = true := by decide +kernel


def case285 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 476796963 453703793 419856086 864047991)
(.leaf 446097176 448410424 415409084 815769278))
(.cutP (.leaf 466994371 514690393 473081951 810956674)
(.leaf 438015140 510087011 468417896 764885951)))
(.cutK (.cutP (.leaf 498801778 443350218 383126047 868332206)
(.leaf 466776844 438180869 379684897 820232116))
(.cutP (.leaf 479104477 494019828 427513473 810187826)
(.leaf 451778554 492474652 425743803 765907911))))
(.cutJ (.cutK (.cutP (.leaf 507326394 472771540 407092374 857107410)
(.leaf 473306334 465987571 402871336 808741622))
(.cutP (.leaf 497504387 534348249 458500686 802658218)
(.leaf 465259455 528081288 453910453 756507816)))
(.cutK (.cutP (.leaf 532258010 460382256 364283298 861628026)
(.leaf 496760231 453758025 361273496 813465738))
(.cutP (.leaf 509118434 508147259 404922338 800917805)
(.leaf 479084266 505662404 403629228 756708121)))))

lemma case285_ok : check case285 ⟨536870912,805306368,107374182,161061273,268435456,536870912,402653184,603979776⟩ = true := by decide +kernel


def case286 : Cover := (.cutA (.cutJ (.leaf 467218712 526510350 474456518 782217244)
(.cutK (.leaf 455729996 463017103 419216652 772569840)
(.leaf 444610346 524498337 471251871 722324769)))
(.cutJ (.leaf 495400869 546065341 466705468 773931611)
(.cutK (.leaf 484455576 478633221 404067821 765735429)
(.leaf 471400953 538219870 452649758 713210158))))

lemma case286_ok : check case286 ⟨536870912,805306368,161061273,214748365,268435456,536870912,402653184,603979776⟩ = true := by decide +kernel


def case287 : Cover := (.cutP (.cutA (.cutJ (.leaf 492590533 667240125 626624204 762681989)
(.leaf 479935644 620347075 566078739 747585183))
(.cutJ (.leaf 525355789 690195925 620282819 751739893)
(.leaf 512949242 635763416 545195908 738128901)))
(.leaf 511369458 698955344 639142096 702724460))

lemma case287_ok : check case287 ⟨536870912,805306368,107374182,214748365,268435456,536870912,603979776,805306368⟩ = true := by decide +kernel


def case288 : Cover := (.cutK (.cutP (.cutA (.cutJ (.leaf 522368355 569331129 473463445 851434921)
(.cutK (.leaf 526737244 514613835 437356528 846421039)
(.leaf 517100419 578640731 490133821 790243489)))
(.cutJ (.leaf 543288747 585785071 466122803 845373779)
(.cutK (.leaf 550884642 531848351 433284351 841323886)
(.leaf 541282141 596185792 485017463 784227427))))
(.leaf 538396043 588902678 479420269 780494461))
(.cutP (.cutA (.leaf 541999557 719452690 607332461 746885293)
(.leaf 567583228 737438320 600284496 739250004))
(.leaf 525566680 730582828 593065876 681205162)))

lemma case288_ok : check case288 ⟨805306368,1073741824,107374182,214748365,0,268435456,402653184,805306368⟩ = true := by decide +kernel


def case289 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 535156443 489505379 395509050 851298343)
(.leaf 498009553 481330742 391503688 802868032))
(.cutP (.leaf 525279761 551467285 445270191 795741557)
(.leaf 489958917 543660779 440765172 749535124)))
(.cutK (.cutP (.leaf 562602866 475342564 347552578 855990507)
(.leaf 523865373 467362011 344946323 807787259))
(.cutP (.leaf 536174881 520232504 384991486 793241493)
(.leaf 503622076 516897569 384132183 749087791))))
(.cutJ (.cutK (.cutP (.leaf 560598462 504293922 384925817 846363439)
(.leaf 520514994 494827016 381131726 797884740))
(.cutP (.leaf 550640530 566488943 433182241 789885961)
(.leaf 512431706 557262503 428776926 743639993)))
(.cutK (.cutP (.leaf 590199367 488580202 332595075 851181074)
(.leaf 548447999 479339474 330369737 802951841))
(.cutP (.leaf 560659575 530674424 367263994 786779044)
(.leaf 525767665 526569722 366807304 742670885)))))
(.cutA (.cutJ (.leaf 520872005 563103460 459731042 767048439)
(.leaf 541433462 553665764 439381966 768773519))
(.cutJ (.leaf 543985615 578073539 453394382 761238215)
(.leaf 564666586 564185028 424975648 762551200))))

lemma case289_ok : check case289 ⟨805306368,1073741824,107374182,214748365,268435456,536870912,402653184,603979776⟩ = true := by decide +kernel


def case290 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 541456535 657471149 565227363 742725070)
(.leaf 513540101 706848909 611725182 683963035))
(.leaf 542776601 648933220 526481083 730293970))
(.cutJ (.cutK (.leaf 566897729 672293966 554829182 735167312)
(.leaf 538590579 721399881 600649808 676298940))
(.leaf 569819038 660299818 509593715 723694786)))
(.leaf 559830487 727081915 615227041 679547271))

lemma case290_ok : check case290 ⟨805306368,1073741824,107374182,214748365,268435456,536870912,603979776,805306368⟩ = true := by decide +kernel


def case291 : Cover := (.cutA (.cutJ (.cutK (.leaf 989279481 409957503 393812015 1364115405)
(.cutP (.cutA (.leaf 792196970 420536795 353171708 1205454536)
(.leaf 845666085 437041143 330934226 1198298658))
(.cutA (.leaf 711902244 415600355 354490572 1104338675)
(.leaf 757573005 430414731 333513340 1097219002))))
(.cutK (.leaf 1017508089 375435338 313846259 1359204668)
(.leaf 890815567 434902502 381344029 1196654534)))
(.cutJ (.cutK (.leaf 1093309213 447421344 368408914 1356496117)
(.cutP (.leaf 950723541 488268602 344854906 1208988670)
(.cutA (.leaf 798256646 443450960 315435590 1091302044)
(.leaf 834664472 455019119 299681335 1086306294))))
(.leaf 1139345716 457668332 331851147 1349361244)))

lemma case291_ok : check case291 ⟨536870912,1073741824,0,107374182,536870912,1073741824,0,402653184⟩ = true := by decide +kernel


def case292 : Cover := (.cutA (.cutJ (.cutK (.leaf 798246115 390523503 397372151 1146298409)
(.cutP (.cutA (.leaf 635237425 410487629 353264748 1004160516)
(.leaf 673876965 423709005 333498169 997092124))
(.cutA (.leaf 557321833 400423381 345986858 902163169)
(.leaf 593040464 415353974 329816002 897286254))))
(.cutK (.leaf 825319457 359979396 322428422 1143912213)
(.cutP (.leaf 667648974 370892433 301822215 987660778)
(.leaf 584943440 362891803 301603287 883905210))))
(.cutJ (.cutK (.leaf 871066244 417963297 372494307 1138740210)
(.cutP (.cutA (.leaf 708171656 435247425 316437654 991214461)
(.leaf 738766645 445409287 301551014 986249475))
(.cutA (.leaf 623189153 426976442 314733021 892309705)
(.leaf 648616853 435844985 300716156 887389678))))
(.leaf 924175999 441890281 341780348 1134388196)))

lemma case292_ok : check case292 ⟨536870912,1073741824,107374182,214748365,536870912,1073741824,0,402653184⟩ = true := by decide +kernel


def case293 : Cover := (.cutJ (.cutK (.cutP (.leaf 632820377 426669701 338488655 1052519724)
(.leaf 598143163 424048259 339489137 1003954530))
(.cutP (.cutA (.cutJ (.cutK (.leaf 544298437 421045494 335583849 968856654)
(.leaf 525243873 437275875 352439150 933580210))
(.leaf 544166700 418356629 328216911 961977746))
(.cutJ (.cutK (.leaf 566947054 429850153 322169565 965210170)
(.leaf 547503473 446114571 338718282 929878686))
(.leaf 567589811 426619236 314008010 958724290)))
(.cutA (.leaf 526175057 434604988 352691181 921626245)
(.leaf 548028197 442943148 339636342 917992699))))
(.cutK (.leaf 648359668 413620290 331734255 1038558090)
(.cutP (.leaf 579576482 420335664 323236657 965642417)
(.leaf 545427800 417472123 323271065 917546809))))

lemma case293_ok : check case293 ⟨536870912,671088640,0,53687091,536870912,805306368,402653184,603979776⟩ = true := by decide +kernel


def case294 : Cover := (.cutJ (.cutK (.cutP (.leaf 678478155 442030833 311757884 1044836687)
(.leaf 640002565 438458685 313429631 996294394))
(.cutP (.cutA (.cutJ (.cutK (.leaf 588593035 438099473 309723170 961899682)
(.leaf 568794818 454391370 325964662 926517706))
(.leaf 589960744 434396303 300875676 955765160))
(.cutJ (.cutK (.leaf 609285031 445847290 298147929 958880692)
(.cutP (.leaf 575996382 448548812 291823654 923452227)
(.leaf 558071146 446300769 291575003 900152599)))
(.leaf 611330157 441733837 288710773 953062068)))
(.cutA (.cutJ (.leaf 558421283 450731552 324681840 914693497)
(.leaf 553801814 430392417 299591010 908168125))
(.cutJ (.leaf 577647214 458025235 313146808 911684412)
(.leaf 573343253 437240445 287783456 905475573)))))
(.cutK (.leaf 697315341 428205540 305412323 1032390076)
(.cutP (.leaf 625037388 433845944 293705987 959267778)
(.leaf 587033672 429901421 294379562 911205126))))

lemma case294_ok : check case294 ⟨671088640,805306368,0,53687091,536870912,805306368,402653184,603979776⟩ = true := by decide +kernel


def case295 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 564461564 421385631 339891392 955758548)
(.leaf 531776808 418673139 339683073 907968005))
(.cutP (.leaf 525733449 455037406 373252383 885974651)
(.leaf 495133157 452890407 372485279 839671880)))
(.cutK (.leaf 574878826 407544122 330854047 940132513)
(.cutP (.leaf 512325118 414576682 322707463 869872623)
(.leaf 480271858 411639718 321529133 822662480))))
(.cutJ (.cutK (.cutP (.leaf 602741187 434870517 314499791 948127038)
(.leaf 566688364 431255247 314955926 900371790))
(.cutP (.leaf 562882085 468396415 346412998 878113592)
(.leaf 529011311 465262346 346242738 831858121)))
(.cutK (.leaf 616066619 420070625 305706439 934022814)
(.cutP (.leaf 550292051 425956219 294468771 863570316)
(.leaf 514810662 421997730 293955780 816406979)))))

lemma case295_ok : check case295 ⟨536870912,805306368,53687091,107374182,536870912,805306368,402653184,603979776⟩ = true := by decide +kernel


def case296 : Cover := (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 520363622 472313425 391326588 899103819)
(.leaf 543336288 481174627 377280860 895350118))
(.leaf 520489172 493700181 410662102 864818422))
(.cutP (.leaf 516009278 534703258 452397508 844490443)
(.leaf 487417466 533908721 451468835 800319824)))
(.cutK (.cutP (.leaf 539241170 453958574 357754611 895795137)
(.leaf 507254809 451695172 357203906 849161651))
(.leaf 524266515 523098689 446670455 829294940)))
(.cutJ (.cutK (.cutP (.cutA (.leaf 565294596 489464388 364176493 891941247)
(.cutJ (.leaf 575383853 497239551 348577655 888831656)
(.leaf 571083040 475547212 321209881 882835994)))
(.leaf 559835446 507901481 381820156 856704119))
(.cutP (.leaf 557530255 549830029 421793999 836135244)
(.leaf 525462947 547808460 421202396 792024320)))
(.cutK (.cutP (.leaf 583115078 467271892 326492251 889230405)
(.leaf 547373729 463836873 326500895 842639581))
(.cutP (.leaf 545256897 504130176 362958006 822563866)
(.leaf 511696299 501287368 362168704 777634347)))))

lemma case296_ok : check case296 ⟨536870912,805306368,0,53687091,536870912,805306368,603979776,805306368⟩ = true := by decide +kernel


def case297 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 490921274 492214757 409872017 819575270)
(.leaf 462308767 490716742 408458834 774948010))
(.leaf 479943269 568530367 503611810 756821092))
(.leaf 506368774 521932843 442540718 803057337))
(.cutJ (.cutK (.cutP (.leaf 526893121 505313963 381523914 811513853)
(.leaf 495113664 502732870 380617750 766950704))
(.leaf 517057025 582525623 476949449 748597583))
(.leaf 546404057 533438951 412648420 796586242)))

lemma case297_ok : check case297 ⟨536870912,805306368,53687091,107374182,536870912,805306368,603979776,805306368⟩ = true := by decide +kernel


def case298 : Cover := (.cutK (.cutP (.cutA (.leaf 663116072 406579811 319873261 1023205546)
(.leaf 715411952 419418668 291700039 1018594187))
(.cutA (.leaf 584633724 400534133 317175375 922878626)
(.leaf 628977832 411151421 290171941 918326598)))
(.cutP (.cutA (.cutJ (.cutK (.leaf 546089437 440625051 351529082 879440615)
(.leaf 507649778 478427219 390256286 812519473))
(.leaf 536654050 434514411 338193583 861298326))
(.cutJ (.cutK (.cutP (.leaf 569236098 425708191 277888706 874518597)
(.leaf 531895703 421358559 277479350 826978541))
(.leaf 552466814 490525102 357926221 807466386))
(.leaf 584529642 445128758 305520877 858060640)))
(.cutA (.leaf 500505225 475420002 388462853 784763461)
(.leaf 541862830 484899729 357536641 779926762))))

lemma case298_ok : check case298 ⟨536870912,805306368,0,107374182,805306368,1073741824,402653184,805306368⟩ = true := by decide +kernel


def case299 : Cover := (.cutJ (.cutK (.cutP (.leaf 719898507 455632356 288767679 1038446427)
(.leaf 677883314 451155261 291002283 989921374))
(.cutP (.cutA (.cutJ (.cutK (.leaf 629071195 453140464 287359928 956116244)
(.cutP (.leaf 594875143 455564939 280259741 920644833)
(.leaf 576089415 453081306 280184678 897350191)))
(.leaf 631748565 448671785 277418168 950583104))
(.cutJ (.cutK (.leaf 647998528 460019986 277285841 953575386)
(.cutP (.leaf 612949355 462178833 269465166 918064183)
(.leaf 593329394 459465680 269551971 894773982)))
(.leaf 651265513 455245048 266914482 948301457)))
(.cutA (.cutJ (.leaf 596006081 464871914 302377688 908928704)
(.leaf 591994780 443699544 276820159 903006006))
(.cutJ (.cutK (.leaf 607339869 454585461 277198977 906395598)
(.leaf 587854723 471069302 292084005 871613424))
(.leaf 609805046 449804527 266620343 900732777)))))
(.cutK (.leaf 741506825 441400546 283109993 1027224053)
(.cutP (.leaf 666292448 446085259 268698673 953925713)
(.leaf 624709578 441104961 269899114 905889419))))

lemma case299_ok : check case299 ⟨805306368,939524096,0,53687091,536870912,805306368,402653184,603979776⟩ = true := by decide +kernel


def case300 : Cover := (.cutJ (.cutK (.cutP (.leaf 757563959 467775178 268807075 1033047352)
(.leaf 712257850 462438161 271518209 984535549))
(.cutP (.cutA (.cutJ (.cutK (.leaf 666112446 466521901 267861210 951231997)
(.cutP (.leaf 630260415 468426003 259371448 915683818)
(.leaf 609832230 465489286 259609368 892397594)))
(.leaf 669929029 461484294 257126300 946194433))
(.cutJ (.cutK (.leaf 683456495 472678043 259029077 949063880)
(.cutP (.leaf 646848119 474337753 249917818 913481253)
(.leaf 625637316 471183293 250296947 890198603)))
(.leaf 687785268 467416608 247988707 944242697)))
(.cutA (.cutJ (.cutK (.leaf 623823233 460649643 268056448 904059118)
(.leaf 604109696 477128707 282638816 869241619))
(.leaf 626820800 455585927 257112841 898633329))
(.cutJ (.cutK (.leaf 639590603 466379355 259486731 901897183)
(.leaf 619667192 482851826 273774694 867046765))
(.leaf 643086639 461070662 248234710 896688439)))))
(.cutK (.leaf 781507411 453416344 264019541 1022833862)
(.cutP (.leaf 703803651 457245311 247319701 949383729)
(.leaf 658905024 451272456 248956954 901368920))))

lemma case300_ok : check case300 ⟨939524096,1073741824,0,53687091,536870912,805306368,402653184,603979776⟩ = true := by decide +kernel


def case301 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 637295838 446694641 292639792 941776002)
(.leaf 598122770 442236279 293666551 894048286))
(.cutP (.leaf 596506593 480088544 323170907 871567286)
(.leaf 559593811 476038010 323521825 825349402)))
(.cutK (.leaf 653099742 431289232 284350798 928903193)
(.cutP (.leaf 584597502 436164751 270536501 858286362)
(.leaf 545948425 431248111 270590457 811161036))))
(.cutJ (.cutK (.cutP (.leaf 668585676 457155822 273643235 936407421)
(.leaf 626526022 451910083 275166036 888701635))
(.cutP (.cutA (.leaf 601732397 471993576 285871795 857377430)
(.leaf 616724892 477321164 277430905 855223779))
(.leaf 587288878 485514611 303683426 819843134)))
(.cutK (.leaf 686508167 441409468 266026907 924550646)
(.cutP (.leaf 615676926 445388108 250058308 853791943)
(.leaf 574105204 439570880 250599391 806698040)))))

lemma case301_ok : check case301 ⟨805306368,1073741824,53687091,107374182,536870912,805306368,402653184,603979776⟩ = true := by decide +kernel


def case302 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.leaf 594874459 504549383 336872413 885983497)
(.leaf 590860149 482464641 309215794 880280621))
(.cutJ (.cutK (.leaf 607607475 493495270 308814536 883365060)
(.leaf 588866000 511436822 325894430 849514320))
(.leaf 609791820 489016595 298027498 877928117)))
(.leaf 595640191 520374440 356694555 849944737))
(.cutP (.leaf 595520719 563171215 394982440 829173184)
(.leaf 560172495 560002096 394673536 785110377)))
(.cutK (.cutP (.cutA (.leaf 596381826 461028346 286321481 874260095)
(.leaf 615949654 467306581 275228887 872180589))
(.leaf 583827212 474800515 300325582 837169830))
(.cutP (.leaf 583874615 515931326 334640249 816917414)
(.leaf 546894989 511885574 334227512 772033962))))

lemma case302_ok : check case302 ⟨805306368,939524096,0,53687091,536870912,805306368,603979776,805306368⟩ = true := by decide +kernel


def case303 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 625219628 500008345 298803455 880949572)
(.leaf 606220524 517939493 315582527 847065919))
(.leaf 627920461 495234073 287573214 875755205))
(.cutJ (.cutK (.cutP (.leaf 626877773 490779769 264368790 878714274)
(.leaf 606290149 487679321 264510402 855814954))
(.leaf 622865711 524090516 305882111 844799937))
(.cutK (.leaf 638901166 483889921 262458509 873742042)
(.leaf 619186341 501144415 277789074 839758667))))
(.cutA (.leaf 603289141 512754481 318321074 835285876)
(.leaf 619313745 518445673 309018393 833060155)))
(.cutP (.cutA (.leaf 605702144 556300647 356159524 814068197)
(.leaf 622780552 562395561 346053500 811773921))
(.leaf 591892845 570799144 371254886 779258405)))
(.cutK (.cutP (.cutA (.leaf 634650059 473296725 264911633 870257283)
(.leaf 652528892 479020457 255298016 868473193))
(.leaf 617011414 484765384 277813720 832516238))
(.cutP (.leaf 619202725 526726814 310158207 812112438)
(.leaf 579027981 521541315 310063306 767267359))))

lemma case303_ok : check case303 ⟨939524096,1073741824,0,53687091,536870912,805306368,603979776,805306368⟩ = true := by decide +kernel


def case304 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 559536366 516760167 356828935 804796796)
(.leaf 524798810 513179633 356375440 760285439))
(.leaf 550806639 594757340 453473544 741742164))
(.leaf 582634425 543799155 386827434 791158050))
(.cutJ (.cutK (.cutP (.leaf 589231185 526857637 335149580 799112777)
(.leaf 551738241 522352883 335105815 754644052))
(.leaf 581560592 605549462 432652754 735938639))
(.leaf 615500020 553188023 364342770 786538935)))

lemma case304_ok : check case304 ⟨805306368,1073741824,53687091,107374182,536870912,805306368,603979776,805306368⟩ = true := by decide +kernel


def case305 : Cover := (.cutK (.cutP (.cutA (.leaf 762141452 431368999 268152261 1014702453)
(.leaf 804061109 442517473 248249452 1011373932))
(.cutA (.leaf 668495026 420956642 267557111 914483512)
(.leaf 703859799 430033195 248399875 911195547)))
(.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 609699804 436771825 251530484 870361058)
(.leaf 568736394 431254030 251622545 822853501))
(.leaf 593320368 501920186 330619374 803196489))
(.leaf 627906169 455545333 278496938 855303612))
(.cutJ (.cutK (.cutP (.leaf 646551799 447147805 229335056 866802514)
(.leaf 602236230 440505859 229837067 819322225))
(.leaf 630603476 512648001 307337962 799540552))
(.cutK (.leaf 655147650 431451004 226533156 852927536)
(.leaf 611023962 465657287 255890880 785274661))))
(.cutA (.leaf 579039380 493806386 331346029 775839843)
(.leaf 612551471 502160714 308945765 772340668))))

lemma case305_ok : check case305 ⟨805306368,1073741824,0,107374182,805306368,1073741824,402653184,805306368⟩ = true := by decide +kernel


def case306 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 500090040 415901782 338851246 860623182)
(.leaf 469402106 413062170 337382263 813768846))
(.leaf 485854441 480983037 415933079 793924336))
(.cutK (.leaf 505508158 401276177 327471540 843140825)
(.leaf 468671813 436613788 359745431 775963780)))
(.cutJ (.cutK (.cutP (.leaf 531838599 427601638 314785252 853070019)
(.leaf 498186306 423898229 313974495 806267740))
(.leaf 518697610 493541977 392555494 786167988))
(.leaf 551811541 448446828 335569622 837112253)))
(.cutA (.leaf 483466467 479918817 415597221 767454653)
(.leaf 514338313 490914161 394263141 760016028)))
(.cutP (.cutA (.leaf 476797337 570013415 503261850 730991088)
(.leaf 511692304 581847822 478271026 723070646))
(.leaf 478039862 628631061 579748908 666547183)))
(.cutK (.cutP (.cutA (.leaf 510196911 394355989 311861650 823740040)
(.leaf 547310835 402886885 286110275 819265732))
(.leaf 497752688 433180340 363422657 744856768))
(.cutP (.leaf 492868839 520878486 441591672 712468410)
(.leaf 427363341 520057593 437821371 621844571))))

lemma case306_ok : check case306 ⟨536870912,805306368,107374182,214748365,536870912,1073741824,402653184,805306368⟩ = true := by decide +kernel


def case307 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 560351288 437766093 294068977 846780524)
(.leaf 523968748 433270023 293833339 800019794))
(.leaf 548251240 504446877 372189716 779705357))
(.leaf 583760753 457695078 313804388 832058135))
(.cutJ (.cutK (.cutP (.leaf 586058314 446683407 276071227 841461289)
(.leaf 547162482 441458637 276343808 794734383))
(.leaf 574939339 514009486 354296489 774236807))
(.leaf 612477536 465974850 295026262 827759454)))
(.cutA (.leaf 541790316 500384726 375670709 753818390)
(.leaf 566317674 508629240 359324636 748574264)))
(.cutP (.cutA (.leaf 543023238 592092559 456252200 716467954)
(.leaf 571246012 601052885 436706265 710878438))
(.leaf 526163030 637978384 520670293 649128481)))
(.cutK (.cutP (.cutA (.leaf 580298440 410721823 264539462 815486804)
(.leaf 609752531 417933097 246260230 812252648))
(.leaf 547477631 438837926 306201012 734032919))
(.cutP (.leaf 550367540 527139752 374307868 700797809)
(.leaf 473825116 521216250 371136933 610570234))))

lemma case307_ok : check case307 ⟨805306368,1073741824,107374182,214748365,536870912,1073741824,402653184,805306368⟩ = true := by decide +kernel


def case308 : Cover := (.cutJ (.cutK (.cutP (.leaf 391732318 234675550 300222739 947991414)
(.leaf 0 0 0 0))
(.cutP (.cutA (.leaf 300433221 291662250 370679943 828910325)
(.leaf 330338473 318267212 356957020 813095110))
(.leaf 0 0 0 0)))
(.cutK (.cutP (.leaf 413673875 237435723 303639300 951355384)
(.leaf 360438275 226308226 277169031 841322726))
(.cutP (.cutA (.cutJ (.cutK (.leaf 281521105 242696496 316787430 803758572)
(.leaf 272704999 292888632 372250894 763695928))
(.cutK (.leaf 286090902 243604322 317961014 804980858)
(.leaf 277071561 294112125 373818063 765296919)))
(.leaf 350030706 323278373 363671864 818251902))
(.cutA (.leaf 272381232 290466115 348715115 732992560)
(.leaf 304033766 315004269 335549862 718496226)))))

lemma case308_ok : check case308 ⟨0,268435456,214748365,322122547,0,536870912,0,402653184⟩ = true := by decide +kernel


def case309 : Cover := (.cutJ (.cutK (.leaf 475676330 300227756 311405881 928340037)
(.cutP (.cutA (.leaf 356190926 340211856 344931549 801191647)
(.leaf 378750631 358593628 334281334 791900837))
(.leaf 0 0 0 0)))
(.cutK (.leaf 514189250 306095175 319951171 933260847)
(.cutP (.cutA (.leaf 385083475 347759104 355207839 807775197)
(.leaf 416132293 368583236 347929193 799536340))
(.leaf 393350587 377648164 366906386 734175010))))

lemma case309_ok : check case309 ⟨268435456,536870912,214748365,322122547,0,536870912,0,402653184⟩ = true := by decide +kernel


def case310 : Cover := (.cutA (.cutJ (.leaf 0 0 0 0)
(.cutK (.cutP (.leaf 307050055 213566142 248946729 730723455)
(.leaf 253787994 198743624 218599878 619346524))
(.cutP (.leaf 300567955 336464938 374774988 670077048)
(.leaf 258424342 329756709 346046068 573945246))))
(.cutJ (.leaf 0 0 0 0)
(.cutK (.leaf 371859364 269813813 254558499 711517313)
(.leaf 365517658 409125283 372960100 634943011))))

lemma case310_ok : check case310 ⟨0,536870912,322122547,429496730,0,536870912,0,402653184⟩ = true := by decide +kernel


def case311 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 350650250 471439140 557595632 788697747)
(.leaf 0 0 0 0))
(.leaf 363617535 682991790 767670893 729838643))
(.cutK (.cutP (.cutA (.leaf 291049231 412623584 498248196 755573625)
(.leaf 331707453 446289892 481494717 733644326))
(.leaf 334221506 481365729 543816342 709481277))
(.leaf 363860949 672518352 754361247 717838962)))
(.cutJ (.cutK (.cutP (.leaf 400248039 512597848 503193912 736547406)
(.leaf 0 0 0 0))
(.leaf 423622231 724116568 695778082 660714888))
(.cutK (.cutP (.cutA (.leaf 367568496 473763741 467596538 717370317)
(.leaf 399279322 496583052 455704452 704800698))
(.leaf 386205593 517881472 490121298 659037958))
(.leaf 437347966 720110565 699190685 657654582))))
(.cutA (.cutJ (.leaf 0 0 0 0)
(.leaf 357830407 694080748 707564212 657247301))
(.leaf 434502283 743386936 656031125 614730803)))

lemma case311_ok : check case311 ⟨0,536870912,214748365,429496730,0,536870912,402653184,805306368⟩ = true := by decide +kernel


def case312 : Cover := (.cutJ (.cutK (.cutP (.leaf 434475629 240183589 307038776 954701465)
(.leaf 378691356 229264253 280754273 844995903))
(.cutP (.cutA (.cutJ (.cutK (.leaf 290623777 244510581 319132472 806200590)
(.leaf 281406924 295332751 375381476 766893608))
(.cutK (.leaf 295119081 245415283 320301817 807417782)
(.leaf 278536869 289200737 367526582 758866789)))
(.cutJ (.cutK (.leaf 330273425 271070775 312461250 796517580)
(.leaf 321601468 324997530 366278239 753755498))
(.leaf 357765100 317259044 358444457 812055384)))
(.cutA (.leaf 280937720 293070344 351987585 736344066)
(.leaf 320644463 320228164 342178928 724011987))))
(.cutK (.cutP (.leaf 454180370 242919319 310421422 958029940)
(.leaf 396068825 232205024 284319965 848645826))
(.cutP (.cutA (.leaf 291909189 262171253 332879741 791252633)
(.leaf 340685035 288173500 327714692 781731102))
(.leaf 320209967 296869443 346901537 713998740))))

lemma case312_ok : check case312 ⟨0,268435456,214748365,322122547,536870912,1073741824,0,402653184⟩ = true := by decide +kernel


def case313 : Cover := (.cutJ (.cutK (.leaf 548675112 311897817 328176095 938102766)
(.cutP (.cutA (.cutJ (.leaf 398913639 351490243 360240757 811010616)
(.leaf 396863101 336079378 339303317 801635322))
(.leaf 450181758 375270085 353093795 806923946))
(.cutA (.leaf 355415454 342831480 334127181 714536532)
(.leaf 385886167 361923216 327273741 707023167))))
(.cutK (.leaf 578041534 316112935 334633888 941604717)
(.cutP (.cutA (.leaf 382021306 298639510 294636818 774366556)
(.leaf 417468190 306457849 265359439 768499192))
(.leaf 383377227 330271094 326576278 692369250))))

lemma case313_ok : check case313 ⟨268435456,536870912,214748365,322122547,536870912,1073741824,0,402653184⟩ = true := by decide +kernel


def case314 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 322889431 216775337 252749237 734798765)
(.leaf 267359525 202270764 222661215 623930041))
(.cutP (.leaf 316107830 342790800 382307052 677619744)
(.leaf 272161441 336561844 354046402 582101961)))
(.cutK (.cutP (.leaf 338058432 219964788 256528651 738842386)
(.leaf 280448826 205771341 226694696 628468612))
(.leaf 292115583 330839546 352832312 611279784)))
(.cutJ (.cutK (.leaf 398681237 276276308 262307046 717484065)
(.cutP (.leaf 364388022 374120055 347915619 645403022)
(.leaf 306544237 358656311 314175577 548837628)))
(.cutK (.leaf 423285388 282650289 269887727 723335260)
(.leaf 345834733 359350924 328118089 590666015))))

lemma case314_ok : check case314 ⟨0,536870912,322122547,429496730,536870912,1073741824,0,402653184⟩ = true := by decide +kernel


def case315 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 352174347 448017563 528871908 761817352)
(.leaf 313625850 448110000 503126422 671088641))
(.leaf 319802192 613532860 679106078 649991446))
(.leaf 334511280 547956354 594696198 687220211))
(.cutJ (.cutK (.cutP (.leaf 424060534 493417656 495530566 721185924)
(.leaf 372009417 484880136 462770498 631853707))
(.leaf 394467853 657679437 642391638 608589774))
(.leaf 421630462 591617789 575014599 663554544)))
(.cutA (.leaf 312365400 631036697 624565889 583017523)
(.leaf 376939591 660370832 575848466 545558944)))

lemma case315_ok : check case315 ⟨0,536870912,214748365,429496730,536870912,1073741824,402653184,805306368⟩ = true := by decide +kernel


def case316 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 514725306 327858649 296651244 915866371)
(.cutP (.leaf 449367480 408907580 357546923 804250707)
(.leaf 0 0 0 0)))
(.cutK (.leaf 566571014 336399793 309742154 921670670)
(.cutP (.cutA (.leaf 443736932 386503194 341539627 792885400)
(.leaf 468385636 402080505 335847399 787402453))
(.leaf 430865560 402117807 341847760 713575759))))
(.cutJ (.cutK (.leaf 545529664 349122058 284858675 907237281)
(.leaf 525794709 475037370 380424481 789888385))
(.cutK (.leaf 607884503 360027661 301847272 913607790)
(.cutP (.leaf 542608592 449110280 362958045 801119003)
(.leaf 460012469 420015612 322680879 699690181)))))
(.cutA (.cutJ (.leaf 0 0 0 0)
(.cutK (.leaf 399901670 287972292 238424520 699348004)
(.leaf 396137131 427232918 343998885 613702176)))
(.cutJ (.leaf 0 0 0 0)
(.cutK (.leaf 421250267 301403334 226098114 690937954)
(.leaf 419308989 439949957 322320792 599435005)))))

lemma case316_ok : check case316 ⟨536870912,1073741824,214748365,429496730,0,536870912,0,402653184⟩ = true := by decide +kernel


def case317 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 477936390 595206456 516783294 706168880)
(.leaf 468484073 749660616 644637070 621986226))
(.cutK (.cutP (.leaf 488966720 561989495 492648684 720027076)
(.leaf 424886390 541659565 452082213 629585370))
(.leaf 493371310 751534687 660614270 623104962)))
(.cutJ (.cutK (.leaf 512347605 615263373 487554097 686198770)
(.leaf 503450317 766689757 605499327 597066975))
(.cutK (.cutP (.leaf 529656362 586480869 469025324 700875949)
(.leaf 454720629 558206457 423272358 610208149))
(.leaf 537273006 773666493 631299245 600592618))))
(.cutA (.leaf 474319048 759020816 600136554 576916057)
(.leaf 504141732 768827185 558482871 552737338)))

lemma case317_ok : check case317 ⟨536870912,1073741824,214748365,429496730,0,536870912,402653184,805306368⟩ = true := by decide +kernel


def case318 : Cover := (.cutP (.cutA (.cutJ (.cutK (.leaf 611103018 344794025 322082396 927315968)
(.cutP (.cutA (.leaf 483033696 389682686 335368345 800971321)
(.leaf 512026041 402186678 320074517 796013726))
(.leaf 472848102 417698846 360734085 724446391)))
(.cutK (.leaf 641787039 341571931 315174742 928426586)
(.cutP (.leaf 505249383 354035037 297262391 780821256)
(.leaf 428837196 344102241 288456647 678603792))))
(.cutJ (.cutK (.leaf 659687645 370680508 317642677 919735537)
(.cutP (.cutA (.leaf 537744047 413139728 306745475 791819081)
(.leaf 560676175 422814322 295027769 788222596))
(.leaf 510071829 439229113 345501477 711280707)))
(.leaf 721108105 425735138 335191011 919334274)))
(.cutA (.cutJ (.cutK (.leaf 434938857 296984749 249021254 706391410)
(.leaf 432029848 443792321 363160980 625671594))
(.cutK (.leaf 465361082 305041631 258621945 712621968)
(.leaf 384935226 379014357 310391841 577525105)))
(.cutJ (.cutK (.leaf 462454482 312539958 238852047 698672461)
(.leaf 461829266 460171603 345018968 612319505))
(.leaf 529345468 405249954 304507616 704146103))))

lemma case318_ok : check case318 ⟨536870912,1073741824,214748365,429496730,536870912,1073741824,0,402653184⟩ = true := by decide +kernel


def case319 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 479206041 524912663 472490130 696682296)
(.leaf 415902337 509506587 433904782 608157824))
(.leaf 451926139 687650767 616057836 583567428))
(.leaf 486888060 613823460 542181260 648463763))
(.cutJ (.cutK (.cutP (.leaf 521189859 541434383 439114266 680255405)
(.leaf 449820399 527038519 411777291 592255747))
(.leaf 496988492 709231494 595677257 566766483))
(.leaf 534944751 612657141 479547658 637990864)))
(.leaf 519302651 743464690 631368374 558073657))

lemma case319_ok : check case319 ⟨536870912,1073741824,214748365,429496730,536870912,1073741824,402653184,805306368⟩ = true := by decide +kernel


def case320 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 354183522 646810630 863741503 944011732)
(.leaf 417467191 715298267 859902147 904655318))
(.cutA (.leaf 330324472 659763350 844410875 862714245)
(.leaf 385475998 719061818 830692456 822375457)))
(.leaf 414141660 924163800 1145035931 883084797))
(.cutK (.cutP (.cutA (.leaf 330437579 610001500 815917595 899376504)
(.leaf 394075239 667487579 810902231 865894550))
(.leaf 381933629 697283929 871790091 855746952))
(.leaf 385064642 876790305 1084445590 828305871)))

lemma case320_ok : check case320 ⟨0,268435456,0,107374182,0,536870912,805306368,1207959552⟩ = true := by decide +kernel


def case321 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.leaf 456412675 766106161 849693971 871210524)
(.leaf 452039360 746742740 839367506 858062116))
(.cutJ (.cutK (.leaf 479080083 739701695 777640996 839326501)
(.leaf 470771056 814215091 849799343 791412877))
(.leaf 500893118 791974718 843205562 837062780)))
(.cutA (.leaf 435515748 768336457 821789889 793612977)
(.leaf 478428824 807040616 813590915 770377678)))
(.cutP (.leaf 489962521 956347426 1049958364 793545651)
(.leaf 456450885 955144090 1010192577 720166632)))
(.cutK (.cutP (.cutA (.leaf 452640626 708869725 794612692 841668776)
(.cutJ (.leaf 491810229 743506986 775093157 823298532)
(.leaf 480409586 694932564 706845806 808426519)))
(.leaf 482625583 779604406 851615526 789574149))
(.leaf 505718162 977500328 1094570754 759818593)))

lemma case321_ok : check case321 ⟨268435456,536870912,0,107374182,0,536870912,805306368,1207959552⟩ = true := by decide +kernel


def case322 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 385905062 758178283 913597663 831723381)
(.leaf 360929873 770869703 893903447 755334665))
(.leaf 367361734 960192098 1106926176 734862946))
(.leaf 387384247 911198486 1042456573 774618199))
(.cutJ (.cutK (.cutP (.leaf 465933783 829329973 850722164 747631486)
(.leaf 426888173 824853421 814450227 670864680))
(.leaf 455308304 1029805334 1048278147 650241044))
(.leaf 492204218 981265126 1012789668 710145735)))

lemma case322_ok : check case322 ⟨0,536870912,107374182,214748365,0,536870912,805306368,1207959552⟩ = true := by decide +kernel


def case323 : Cover := (.cutP (.cutA (.leaf 393804202 1214871167 1427857474 784407161)
(.leaf 520364235 1319046051 1433928198 695101312))
(.leaf 513375689 1396989173 1559706960 724775733))

lemma case323_ok : check case323 ⟨0,536870912,0,214748365,0,536870912,1207959552,1610612736⟩ = true := by decide +kernel


def case324 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 377645323 635376329 828202528 881510412)
(.leaf 347749815 643914870 804715287 795295174))
(.leaf 351699232 826203893 1019521957 769460579))
(.leaf 372153279 771681418 949176333 818596543))
(.cutJ (.cutK (.cutP (.leaf 495753111 688898292 752468586 833977763)
(.leaf 451293342 703627998 760926674 748880529))
(.leaf 474285060 907231697 1017200624 721141232))
(.cutK (.cutP (.leaf 458486538 600379023 636328033 789787770)
(.leaf 409724701 611963729 640118027 701257832))
(.leaf 432208858 810160854 886649068 676114609))))
(.cutA (.leaf 357110701 858666887 972780783 711748604)
(.leaf 469709315 924669895 968406122 666752646)))
(.cutP (.leaf 485991680 1245237812 1451562846 740988870)
(.leaf 419178829 1282778658 1402553225 595252992)))

lemma case324_ok : check case324 ⟨0,536870912,0,214748365,536870912,1073741824,805306368,1610612736⟩ = true := by decide +kernel


def case325 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 520510416 780628468 779800518 823831441)
(.leaf 510335508 854155130 850588094 773386795))
(.cutK (.cutP (.leaf 511738099 728652940 713112323 820716024)
(.leaf 488860866 730026361 711012490 780209711))
(.leaf 509813382 831193182 848985664 762341964)))
(.cutJ (.cutK (.cutP (.leaf 533792517 787404330 747989793 811357100)
(.leaf 503421838 770442469 713203448 768852442))
(.leaf 546121664 888358282 852448257 758715865))
(.cutK (.cutP (.leaf 548193326 757149934 705798171 807619810)
(.leaf 522575617 757155460 702955038 767202207))
(.leaf 549033402 863711741 851635363 749087432))))
(.cutA (.leaf 517292528 839790402 807619312 752424102)
(.leaf 552644150 867837601 803123595 738121414)))
(.cutP (.leaf 573844299 1030875022 1049015892 744560099)
(.leaf 528235363 1014510833 985863260 672390500)))

lemma case325_ok : check case325 ⟨536870912,805306368,0,107374182,0,268435456,805306368,1207959552⟩ = true := by decide +kernel


def case326 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 528410996 718118011 703868364 808876014)
(.leaf 501051672 772858492 762064664 750359095))
(.leaf 527765470 718013016 682775560 795985241))
(.cutJ (.cutK (.cutP (.leaf 543226419 697852056 615422042 797244951)
(.leaf 516007714 697591212 613318904 756276693))
(.leaf 541304454 797992314 750708197 738582632))
(.cutK (.cutP (.leaf 535371242 643513233 536094321 785880991)
(.leaf 506654447 642772765 534371267 744294507))
(.leaf 530908609 737778209 661337923 727071499))))
(.cutA (.leaf 503469551 778296049 763149960 727565893)
(.leaf 542288621 800557277 752455210 716128770)))
(.cutP (.leaf 561313984 950735833 968076367 720505800)
(.leaf 513478121 963566807 972398522 646410741)))

lemma case326_ok : check case326 ⟨536870912,805306368,0,107374182,268435456,536870912,805306368,1207959552⟩ = true := by decide +kernel


def case327 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 566623401 819250088 750758088 801091605)
(.leaf 532472577 798316464 710665743 758548028))
(.leaf 579145117 918450178 855374772 746745371))
(.cutK (.cutP (.cutA (.leaf 556986261 758133178 675647543 786209304)
(.leaf 573480229 770200039 673660056 781962853))
(.leaf 553533672 780664066 695997411 756539240))
(.leaf 585369693 892259609 855143850 738219852)))
(.cutJ (.cutK (.cutP (.leaf 597138870 847789542 754123846 792491341)
(.leaf 559296248 823054727 708704864 749925912))
(.leaf 609750912 945140061 859059535 736788108))
(.cutK (.cutP (.cutA (.leaf 589351240 781499102 671801209 778068918)
(.cutJ (.leaf 588043823 792095873 659113918 774485164)
(.leaf 588488794 754870212 600242389 770694257)))
(.leaf 582057633 801189948 689859016 747636026))
(.leaf 619118510 917513289 859249130 729144261))))
(.cutA (.cutJ (.leaf 554325091 886136940 777443904 724083777)
(.leaf 563330343 868657552 786081462 717037891))
(.cutJ (.leaf 581352482 907819218 771742921 714755945)
(.leaf 592962143 890072138 784128985 708205682))))

lemma case327_ok : check case327 ⟨805306368,1073741824,0,107374182,0,268435456,805306368,1006632960⟩ = true := by decide +kernel


def case328 : Cover := (.cutP (.cutA (.leaf 593089915 1044194364 1010147984 691939931)
(.leaf 627631177 1071442642 1019121590 681913965))
(.leaf 587857325 1058110220 970576707 642072367))

lemma case328_ok : check case328 ⟨805306368,1073741824,0,107374182,0,268435456,1006632960,1207959552⟩ = true := by decide +kernel


def case329 : Cover := (.cutK (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 578230873 717028944 598346666 787662395)
(.leaf 548156736 715569587 595888498 746764310))
(.leaf 578461304 819709334 740639049 728876319))
(.cutK (.cutP (.leaf 571422513 659000603 512079500 777509045)
(.leaf 539675666 657054044 510296234 735991545))
(.leaf 568622790 754878947 642070097 718587738)))
(.cutJ (.cutK (.cutP (.cutA (.leaf 586450323 712430642 562250395 769906935)
(.cutJ (.leaf 587964972 720622860 547363332 766710859)
(.leaf 586505402 688820113 499656568 762519672)))
(.leaf 577693059 731060808 579900726 738787760))
(.leaf 612813880 838622267 731601614 720735860))
(.cutK (.cutP (.leaf 604576475 672480237 490369136 770457438)
(.leaf 569953213 669423762 488514616 728996786))
(.leaf 603382780 769807243 624633232 711439619))))
(.cutA (.leaf 577679193 819644997 742856524 706702089)
(.leaf 610012868 836156260 734127786 698796109)))
(.cutP (.leaf 637379392 989018251 944451694 694891313)
(.leaf 578009964 994771133 941814602 621519787)))

lemma case329_ok : check case329 ⟨805306368,1073741824,0,107374182,268435456,536870912,805306368,1207959552⟩ = true := by decide +kernel


def case330 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 528499266 877015471 809767438 701145718)
(.leaf 477111904 859006505 759289464 624920017))
(.leaf 525535242 1076466024 1010098934 603979777))
(.cutK (.leaf 551054971 893012945 864650776 673135937)
(.leaf 500415087 1024542602 990146752 576120735)))
(.cutJ (.cutK (.cutP (.leaf 579192705 911101120 779474924 671647639)
(.leaf 516806405 882004542 716837999 595851712))
(.leaf 582961127 1109607857 981785904 574640810))
(.cutK (.cutP (.leaf 568771195 858906446 776244899 649021239)
(.leaf 506795241 836741295 713290167 574967928))
(.leaf 561487891 1058159376 976262677 552146592))))

lemma case330_ok : check case330 ⟨536870912,1073741824,107374182,214748365,0,536870912,805306368,1207959552⟩ = true := by decide +kernel


def case331 : Cover := (.cutP (.cutA (.cutJ (.leaf 596148980 1394953964 1431408560 646268146)
(.leaf 578124405 1348095397 1421189606 622296591))
(.cutJ (.cutK (.leaf 652026431 1301801867 1292412294 615292926)
(.leaf 609302239 1452892252 1448915508 531739170))
(.leaf 666761520 1407037324 1455852156 596776796)))
(.leaf 653198415 1459788199 1441339536 566637060))

lemma case331_ok : check case331 ⟨536870912,1073741824,0,214748365,0,536870912,1207959552,1610612736⟩ = true := by decide +kernel


def case332 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 529740689 665764331 616033908 781889047)
(.cutJ (.leaf 559028328 681590608 581481116 773373476)
(.leaf 544060722 628270110 509543858 759532381)))
(.leaf 533525505 725031023 679347863 720849082))
(.leaf 575086231 940323357 962723545 691939931))
(.cutK (.cutP (.leaf 554543569 612870708 531664748 771412226)
(.leaf 490322202 616611912 534041284 683396642))
(.leaf 529616703 819750095 793422201 657355947)))

lemma case332_ok : check case332 ⟨536870912,805306368,0,107374182,536870912,1073741824,805306368,1207959552⟩ = true := by decide +kernel


def case333 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 561497144 605826737 437834588 766274513)
(.leaf 528178375 603193633 436345627 724054449))
(.leaf 555928287 695549081 556206124 707198406))
(.leaf 584639905 640068958 480637637 753770197))
(.cutJ (.cutK (.cutP (.leaf 595283598 617421974 412932110 760264761)
(.leaf 558959820 613627811 411549045 718099725))
(.leaf 590916674 707970013 533645724 701103516))
(.cutK (.leaf 609348445 604346673 409042426 748865044)
(.leaf 575426955 650911837 455273145 689537629))))
(.leaf 600435014 741309056 616714340 702037750))
(.cutP (.leaf 606109971 851420627 731244874 672334029)
(.leaf 541233730 855688918 729360578 596463832)))
(.cutK (.cutP (.cutA (.leaf 581362110 587163217 418663872 739758955)
(.leaf 619154545 597003243 392663646 736023405))
(.leaf 555802217 624263375 458144145 670990233))
(.leaf 610420017 832349657 725880542 644321215)))

lemma case333_ok : check case333 ⟨805306368,1073741824,0,107374182,536870912,1073741824,805306368,1207959552⟩ = true := by decide +kernel


def case334 : Cover := (.cutA (.leaf 559063114 971934921 970292791 639558868)
(.cutJ (.leaf 607393144 984744753 906855384 621300374)
(.leaf 549414915 845980861 707941226 586419380)))

lemma case334_ok : check case334 ⟨536870912,1073741824,107374182,214748365,536870912,1073741824,805306368,1207959552⟩ = true := by decide +kernel


def case335 : Cover := (.cutP (.leaf 685017990 1344842422 1449829674 639016349)
(.leaf 561329923 1346007843 1362498613 502770468))

lemma case335_ok : check case335 ⟨536870912,1073741824,0,214748365,536870912,1073741824,1207959552,1610612736⟩ = true := by decide +kernel


def case336 : Cover := (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 376530334 999308675 1068199928 682978326)
(.leaf 460016073 1044012590 991768792 603321530))
(.leaf 472708224 1158570775 1188077952 612465103))
(.leaf 513217433 1619302326 1695675946 596320658))
(.cutK (.cutP (.leaf 434497239 997392453 1056164132 613778592)
(.leaf 347954067 1023218539 1001583971 463569839))
(.leaf 392504447 1507262230 1530432176 463141844)))
(.cutJ (.cutK (.cutP (.cutA (.leaf 523048954 1071437151 937654845 559787808)
(.leaf 572142254 1089550270 895952529 532184685))
(.leaf 535538053 1149024100 973711443 474538197))
(.leaf 633283443 1631593873 1523789328 453406058))
(.cutK (.cutP (.leaf 538549871 1028002020 957519270 526784720)
(.leaf 410842381 1013767894 848949506 388093230))
(.leaf 502898858 1517113325 1418879880 382815816))))

lemma case336_ok : check case336 ⟨0,1073741824,214748365,429496730,0,1073741824,805306368,1610612736⟩ = true := by decide +kernel


def case337 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 655889533 230886049 343651963 1342177281)
(.leaf 593512022 221457872 319538617 1229994225))
(.cutP (.cutA (.leaf 427738300 234867804 366846364 1153519444)
(.leaf 524668148 247489168 305265523 1150723577))
(.cutA (.leaf 378789237 228403098 341461858 1044453459)
(.leaf 462374318 241963467 294157733 1041726357))))
(.cutK (.leaf 655261090 199801983 303059868 1284163596)
(.cutP (.leaf 489264523 219828995 330784587 1114804008)
(.leaf 426023508 207496081 300047599 999374749))))
(.leaf 912275843 334112924 358693633 1333179162))
(.cutA (.cutJ (.cutK (.leaf 564782499 234859948 323945718 1117026961)
(.cutP (.cutA (.leaf 330468129 221083537 314838903 935083190)
(.leaf 401372602 235486950 280353167 932436124))
(.cutA (.leaf 283001651 212702084 286749811 825316255)
(.leaf 341910643 227835250 263550758 822763630))))
(.leaf 520787254 221746039 299563759 1048064290))
(.leaf 736757779 325026523 351710777 1108590688)))

lemma case337_ok : check case337 ⟨0,536870912,0,214748365,1073741824,1610612736,0,402653184⟩ = true := by decide +kernel


def case338 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 333248541 260379945 399627846 996489980)
(.leaf 298671322 290120637 436025230 922084278))
(.leaf 312338587 263546173 399704908 965081268))
(.leaf 424886220 300168594 368626266 993454622))
(.cutA (.leaf 298846616 286260594 408754276 891182064)
(.leaf 371011339 297640102 356318633 888218404)))
(.cutP (.leaf 357206133 416995992 573703351 879440615)
(.leaf 315531779 415340381 543827530 778764360)))
(.cutK (.cutP (.cutA (.leaf 291556429 235458707 360956813 932020951)
(.leaf 376503008 235222211 286429293 935248080))
(.leaf 329987578 263962115 367323237 841884621))
(.leaf 328833435 398836653 540851435 805306369)))

lemma case338_ok : check case338 ⟨0,268435456,0,107374182,1073741824,1610612736,402653184,805306368⟩ = true := by decide +kernel


def case339 : Cover := (.cutJ (.cutK (.cutP (.leaf 579380984 349459561 349864264 1012645821)
(.cutA (.leaf 434957238 303467211 300835605 885837006)
(.leaf 491417160 310725034 259015651 883881583)))
(.cutP (.cutA (.leaf 413547847 374683280 381917396 844981434)
(.leaf 473700011 382133745 331530373 842830227))
(.leaf 424580040 421363928 426920061 767811397)))
(.cutK (.leaf 564839469 313849388 327373176 956551847)
(.cutP (.leaf 429699460 331627036 325587929 807794152)
(.leaf 361656931 326180319 317128755 700311985))))

lemma case339_ok : check case339 ⟨268435456,536870912,0,107374182,1073741824,1610612736,402653184,805306368⟩ = true := by decide +kernel


def case340 : Cover := (.cutA (.cutJ (.cutK (.cutP (.leaf 337699795 325345425 424333596 811515653)
(.leaf 289768015 317888647 392413273 706127584))
(.leaf 294679066 470250896 566770186 679311492))
(.leaf 306928415 391733016 465979753 728390086))
(.cutJ (.cutK (.cutP (.leaf 440961209 341706012 344141678 801548525)
(.leaf 374521130 336316880 334256382 696553781))
(.leaf 394387933 494664630 514211277 668763858))
(.leaf 419045735 386866018 383318509 730470720)))

lemma case340_ok : check case340 ⟨0,536870912,107374182,214748365,1073741824,1610612736,402653184,805306368⟩ = true := by decide +kernel


def case341 : Cover := (.cutK (.cutP (.cutA (.leaf 636119267 179017141 274743529 1221249727)
(.leaf 816269011 177201767 173660271 1229968280))
(.leaf 632234202 177004278 233596920 990006419))
(.cutP (.cutA (.cutJ (.cutK (.leaf 349363820 235511031 345646346 876593280)
(.leaf 262566839 317897480 436936488 719971821))
(.leaf 267341405 214514420 301647319 785724266))
(.leaf 527398801 283739419 291239259 887580166))
(.leaf 363772285 343138207 397062546 654509536)))

lemma case341_ok : check case341 ⟨0,536870912,0,214748365,1610612736,2147483648,0,805306368⟩ = true := by decide +kernel


def case342 : Cover := (.cutP (.leaf 1159008555 420909101 357302875 1356954777)
(.cutA (.leaf 832940889 332529576 277802522 1102907793)
(.leaf 903500468 342148596 231303259 1098819042)))

lemma case342_ok : check case342 ⟨536870912,1073741824,0,214748365,1073741824,1610612736,0,402653184⟩ = true := by decide +kernel


def case343 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.leaf 690120036 362723942 259497630 1005513546)
(.leaf 602409579 353504703 260738088 899987793))
(.cutP (.cutA (.leaf 527791536 390914243 292001937 841031724)
(.leaf 576382113 400318667 260455179 839505734))
(.leaf 509731935 422569140 324820914 760394362)))
(.cutK (.leaf 677133499 320298701 240344407 958215170)
(.leaf 566872430 387636085 307420082 809596686)))
(.cutJ (.cutK (.leaf 824768085 431072934 286241583 1000372219)
(.cutP (.cutA (.leaf 620105744 409948859 234886122 838194671)
(.leaf 659570977 419573045 213871762 837056107))
(.leaf 577876657 430252091 259935681 755037790)))
(.leaf 786405004 398105233 246940016 959476330)))
(.cutA (.cutJ (.cutK (.cutP (.leaf 517728715 343554245 258072848 794806380)
(.leaf 436378606 332621396 251084451 690072492))
(.leaf 469491019 486795968 413798062 661616394))
(.leaf 500859936 369251052 284934795 731978511))
(.cutJ (.cutK (.leaf 618922272 405477552 279973821 789941024)
(.leaf 528691366 487797562 347829714 656451935))
(.leaf 563678802 366264828 226516319 733121421))))

lemma case343_ok : check case343 ⟨536870912,1073741824,0,214748365,1073741824,1610612736,402653184,805306368⟩ = true := by decide +kernel


def case344 : Cover := (.cutK (.leaf 1097033574 309150153 293704529 1257158825)
(.cutP (.leaf 735682386 330964405 255564097 921355119)
(.leaf 494204715 288041810 224174520 664532595)))

lemma case344_ok : check case344 ⟨536870912,1073741824,0,214748365,1610612736,2147483648,0,805306368⟩ = true := by decide +kernel


def case345 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 431074744 210552736 265883386 887751152)
(.cutP (.leaf 309445043 236626567 291273691 736451467)
(.leaf 253698365 222369112 257145741 624161778)))
(.leaf 367419328 186530820 220167539 801563602))
(.leaf 561048525 311267119 324877199 880055166))
(.cutA (.cutJ (.cutK (.leaf 292978660 177412143 198299795 650904357)
(.leaf 216754553 244706305 250076846 510482082))
(.leaf 193762405 128333162 116767194 531229102))
(.leaf 382387127 270915250 238343171 644245096)))
(.cutP (.cutA (.leaf 278945935 472830584 496658370 601175436)
(.leaf 365042961 508804606 485751388 592089425))
(.leaf 274355989 533391226 494970527 429496731)))
(.cutK (.leaf 462972977 163038052 157626615 705525067)
(.leaf 195439612 452588867 367457654 361266784)))

lemma case345_ok : check case345 ⟨0,536870912,214748365,429496730,1073741824,2147483648,0,805306368⟩ = true := by decide +kernel


def case346 : Cover := (.cutJ (.cutK (.cutP (.cutA (.leaf 629037036 309845672 256869394 874864982)
(.leaf 678173862 312023048 214305336 871127668))
(.leaf 509004451 327964001 274510567 661782736))
(.cutP (.cutA (.leaf 424879710 487747044 389270344 585933490)
(.leaf 469753025 478284576 326339092 581486035))
(.leaf 333199160 542567763 416249547 405726517)))
(.cutK (.leaf 549582784 175079321 134653727 709265668)
(.leaf 273953921 434389553 284557902 367186952)))

lemma case346_ok : check case346 ⟨536870912,1073741824,214748365,429496730,1073741824,2147483648,0,805306368⟩ = true := by decide +kernel


def case347 : Cover := (.cutP (.cutA (.cutJ (.cutK (.cutP (.cutA (.leaf 336536115 712162569 871769657 749280627)
(.leaf 474059768 709720244 761343579 737451390))
(.leaf 393078571 825235221 915800453 615568464))
(.leaf 425568223 1296121039 1452529492 593836796))
(.leaf 418042912 1151206217 1249048573 618146629))
(.cutJ (.cutK (.cutP (.cutA (.cutJ (.leaf 563574650 701424846 641668758 729434639)
(.leaf 493615967 579371275 501103706 675644911))
(.cutJ (.cutK (.cutP (.leaf 581851629 520238150 331697413 723641636)
(.leaf 498054859 511661481 328815814 630940225))
(.leaf 550261296 706090198 561943444 608473596))
(.leaf 574928435 578274625 419150035 677094842)))
(.leaf 533325026 828079629 785907881 581970839))
(.leaf 627928519 1356954780 1453498326 556438062))
(.cutK (.cutP (.leaf 506316655 514400559 440291774 632814459)
(.leaf 301825563 508073428 402168153 399766001))
(.leaf 412984999 1052332327 1052395424 417749777))))
(.cutA (.leaf 365620344 1376755529 1332988866 435117036)
(.leaf 480828097 1390111013 1257116161 406367181)))

lemma case347_ok : check case347 ⟨0,1073741824,0,429496730,1073741824,2147483648,805306368,1610612736⟩ = true := by decide +kernel


def case348 : Cover := (.cutJ (.cutK (.cutP (.cutA (.cutJ (.cutK (.leaf 546351444 1858202701 2094818800 699422346)
(.leaf 479659272 2211317538 2439287626 572047681))
(.leaf 484395239 2121851944 2302199750 580431991))
(.cutJ (.cutK (.cutP (.leaf 665445956 1805784112 1910805016 536870913)
(.leaf 574795008 1776358003 1751024269 436623475))
(.leaf 681399068 2336209955 2458241593 423063319))
(.leaf 711730546 2245020248 2397125756 484005114)))
(.cutA (.leaf 484462445 2337136161 2375347789 478699493)
(.leaf 586644272 2324278335 2211431465 350263963)))
(.cutP (.leaf 792532351 3122351690 3473231602 595118874)
(.leaf 604176927 3243604746 3398290886 420702089)))
(.cutK (.cutP (.leaf 614746430 2151574762 2343567589 536870913)
(.leaf 351301468 2226808544 2212181493 277962063))
(.leaf 501966545 3315822706 3486030106 342232985)))

lemma case348_ok : check case348 ⟨0,1073741824,0,429496730,0,2147483648,1610612736,3221225472⟩ = true := by decide +kernel

lemma part0 (H : SoundLeaves) : Box.Clear ⟨0,536870912,0,107374182,0,536870912,0,402653184⟩ :=
(Box.splitA ⟨0,536870912,0,107374182,0,536870912,0,402653184⟩
(Box.splitJ ⟨0,268435456,0,107374182,0,536870912,0,402653184⟩
(Box.splitK ⟨0,268435456,0,107374182,0,268435456,0,402653184⟩
(check_sound H case0 _ case0_ok)
(Box.splitP ⟨0,268435456,0,107374182,0,268435456,201326592,402653184⟩
(Box.splitA ⟨0,268435456,0,53687091,0,268435456,201326592,402653184⟩
(Box.splitJ ⟨0,134217728,0,53687091,0,268435456,201326592,402653184⟩
(Box.splitK ⟨0,134217728,0,53687091,0,134217728,201326592,402653184⟩
(check_sound H case1 _ case1_ok)
(Box.splitP ⟨0,134217728,0,53687091,0,134217728,301989888,402653184⟩
(check_sound H case2 _ case2_ok)
(check_sound H case3 _ case3_ok)))
(Box.splitK ⟨0,134217728,0,53687091,134217728,268435456,201326592,402653184⟩
(check_sound H case4 _ case4_ok)
(Box.splitP ⟨0,134217728,0,53687091,134217728,268435456,301989888,402653184⟩
(check_sound H case5 _ case5_ok)
(check_sound H case6 _ case6_ok))))
(check_sound H case7 _ case7_ok))
(Box.splitA ⟨0,268435456,53687091,107374182,0,268435456,201326592,402653184⟩
(check_sound H case8 _ case8_ok)
(check_sound H case9 _ case9_ok))))
(Box.splitK ⟨0,268435456,0,107374182,268435456,536870912,0,402653184⟩
(check_sound H case10 _ case10_ok)
(Box.splitP ⟨0,268435456,0,107374182,268435456,536870912,201326592,402653184⟩
(Box.splitA ⟨0,268435456,0,53687091,268435456,536870912,201326592,402653184⟩
(Box.splitJ ⟨0,134217728,0,53687091,268435456,536870912,201326592,402653184⟩
(Box.splitK ⟨0,134217728,0,53687091,268435456,402653184,201326592,402653184⟩
(check_sound H case11 _ case11_ok)
(Box.splitP ⟨0,134217728,0,53687091,268435456,402653184,301989888,402653184⟩
(check_sound H case12 _ case12_ok)
(check_sound H case13 _ case13_ok)))
(Box.splitK ⟨0,134217728,0,53687091,402653184,536870912,201326592,402653184⟩
(check_sound H case14 _ case14_ok)
(check_sound H case15 _ case15_ok)))
(check_sound H case16 _ case16_ok))
(Box.splitA ⟨0,268435456,53687091,107374182,268435456,536870912,201326592,402653184⟩
(check_sound H case17 _ case17_ok)
(check_sound H case18 _ case18_ok)))))
(Box.splitJ ⟨268435456,536870912,0,107374182,0,536870912,0,402653184⟩
(Box.splitK ⟨268435456,536870912,0,107374182,0,268435456,0,402653184⟩
(check_sound H case19 _ case19_ok)
(Box.splitP ⟨268435456,536870912,0,107374182,0,268435456,201326592,402653184⟩
(check_sound H case20 _ case20_ok)
(check_sound H case21 _ case21_ok)))
(Box.splitK ⟨268435456,536870912,0,107374182,268435456,536870912,0,402653184⟩
(check_sound H case22 _ case22_ok)
(Box.splitP ⟨268435456,536870912,0,107374182,268435456,536870912,201326592,402653184⟩
(check_sound H case23 _ case23_ok)
(check_sound H case24 _ case24_ok)))))

lemma part1 (H : SoundLeaves) : Box.Clear ⟨0,536870912,107374182,214748365,0,536870912,0,402653184⟩ :=
(Box.splitA ⟨0,536870912,107374182,214748365,0,536870912,0,402653184⟩
(Box.splitJ ⟨0,268435456,107374182,214748365,0,536870912,0,402653184⟩
(Box.splitK ⟨0,268435456,107374182,214748365,0,268435456,0,402653184⟩
(check_sound H case25 _ case25_ok)
(Box.splitP ⟨0,268435456,107374182,214748365,0,268435456,201326592,402653184⟩
(check_sound H case26 _ case26_ok)
(check_sound H case27 _ case27_ok)))
(Box.splitK ⟨0,268435456,107374182,214748365,268435456,536870912,0,402653184⟩
(check_sound H case28 _ case28_ok)
(Box.splitP ⟨0,268435456,107374182,214748365,268435456,536870912,201326592,402653184⟩
(check_sound H case29 _ case29_ok)
(check_sound H case30 _ case30_ok))))
(Box.splitJ ⟨268435456,536870912,107374182,214748365,0,536870912,0,402653184⟩
(check_sound H case31 _ case31_ok)
(check_sound H case32 _ case32_ok)))

lemma part2 (H : SoundLeaves) : Box.Clear ⟨0,268435456,0,107374182,0,268435456,402653184,805306368⟩ :=
(Box.splitK ⟨0,268435456,0,107374182,0,268435456,402653184,805306368⟩
(Box.splitP ⟨0,268435456,0,107374182,0,268435456,402653184,603979776⟩
(Box.splitA ⟨0,268435456,0,53687091,0,268435456,402653184,603979776⟩
(Box.splitJ ⟨0,134217728,0,53687091,0,268435456,402653184,603979776⟩
(Box.splitK ⟨0,134217728,0,53687091,0,134217728,402653184,603979776⟩
(Box.splitP ⟨0,134217728,0,53687091,0,134217728,402653184,503316480⟩
(check_sound H case33 _ case33_ok)
(check_sound H case34 _ case34_ok))
(check_sound H case35 _ case35_ok))
(Box.splitK ⟨0,134217728,0,53687091,134217728,268435456,402653184,603979776⟩
(Box.splitP ⟨0,134217728,0,53687091,134217728,268435456,402653184,503316480⟩
(Box.splitA ⟨0,134217728,0,26843545,134217728,268435456,402653184,503316480⟩
(check_sound H case36 _ case36_ok)
(check_sound H case37 _ case37_ok))
(check_sound H case38 _ case38_ok))
(check_sound H case39 _ case39_ok)))
(Box.splitJ ⟨134217728,268435456,0,53687091,0,268435456,402653184,603979776⟩
(Box.splitK ⟨134217728,268435456,0,53687091,0,134217728,402653184,603979776⟩
(check_sound H case40 _ case40_ok)
(check_sound H case41 _ case41_ok))
(Box.splitK ⟨134217728,268435456,0,53687091,134217728,268435456,402653184,603979776⟩
(Box.splitP ⟨134217728,268435456,0,53687091,134217728,268435456,402653184,503316480⟩
(check_sound H case42 _ case42_ok)
(check_sound H case43 _ case43_ok))
(check_sound H case44 _ case44_ok))))
(Box.splitA ⟨0,268435456,53687091,107374182,0,268435456,402653184,603979776⟩
(check_sound H case45 _ case45_ok)
(check_sound H case46 _ case46_ok)))
(Box.splitP ⟨0,268435456,0,107374182,0,268435456,603979776,805306368⟩
(check_sound H case47 _ case47_ok)
(check_sound H case48 _ case48_ok)))

lemma part3 (H : SoundLeaves) : Box.Clear ⟨0,268435456,0,53687091,268435456,536870912,402653184,603979776⟩ :=
(Box.splitA ⟨0,268435456,0,53687091,268435456,536870912,402653184,603979776⟩
(Box.splitJ ⟨0,134217728,0,53687091,268435456,536870912,402653184,603979776⟩
(Box.splitK ⟨0,134217728,0,53687091,268435456,402653184,402653184,603979776⟩
(Box.splitP ⟨0,134217728,0,53687091,268435456,402653184,402653184,503316480⟩
(Box.splitA ⟨0,134217728,0,26843545,268435456,402653184,402653184,503316480⟩
(check_sound H case49 _ case49_ok)
(check_sound H case50 _ case50_ok))
(check_sound H case51 _ case51_ok))
(check_sound H case52 _ case52_ok))
(Box.splitK ⟨0,134217728,0,53687091,402653184,536870912,402653184,603979776⟩
(Box.splitP ⟨0,134217728,0,53687091,402653184,536870912,402653184,503316480⟩
(Box.splitA ⟨0,134217728,0,26843545,402653184,536870912,402653184,503316480⟩
(check_sound H case53 _ case53_ok)
(check_sound H case54 _ case54_ok))
(check_sound H case55 _ case55_ok))
(Box.splitP ⟨0,134217728,0,53687091,402653184,536870912,503316480,603979776⟩
(check_sound H case56 _ case56_ok)
(check_sound H case57 _ case57_ok))))
(Box.splitJ ⟨134217728,268435456,0,53687091,268435456,536870912,402653184,603979776⟩
(Box.splitK ⟨134217728,268435456,0,53687091,268435456,402653184,402653184,603979776⟩
(Box.splitP ⟨134217728,268435456,0,53687091,268435456,402653184,402653184,503316480⟩
(check_sound H case58 _ case58_ok)
(check_sound H case59 _ case59_ok))
(Box.splitP ⟨134217728,268435456,0,53687091,268435456,402653184,503316480,603979776⟩
(check_sound H case60 _ case60_ok)
(check_sound H case61 _ case61_ok)))
(Box.splitK ⟨134217728,268435456,0,53687091,402653184,536870912,402653184,603979776⟩
(Box.splitP ⟨134217728,268435456,0,53687091,402653184,536870912,402653184,503316480⟩
(check_sound H case62 _ case62_ok)
(check_sound H case63 _ case63_ok))
(Box.splitP ⟨134217728,268435456,0,53687091,402653184,536870912,503316480,603979776⟩
(check_sound H case64 _ case64_ok)
(check_sound H case65 _ case65_ok)))))

lemma part4 (H : SoundLeaves) : Box.Clear ⟨0,268435456,53687091,107374182,268435456,536870912,402653184,603979776⟩ :=
(Box.splitA ⟨0,268435456,53687091,107374182,268435456,536870912,402653184,603979776⟩
(Box.splitJ ⟨0,134217728,53687091,107374182,268435456,536870912,402653184,603979776⟩
(check_sound H case66 _ case66_ok)
(check_sound H case67 _ case67_ok))
(check_sound H case68 _ case68_ok))

lemma part5 (H : SoundLeaves) : Box.Clear ⟨0,268435456,0,107374182,268435456,536870912,603979776,805306368⟩ :=
(Box.splitP ⟨0,268435456,0,107374182,268435456,536870912,603979776,805306368⟩
(Box.splitA ⟨0,268435456,0,53687091,268435456,536870912,603979776,805306368⟩
(check_sound H case69 _ case69_ok)
(check_sound H case70 _ case70_ok))
(check_sound H case71 _ case71_ok))

lemma part6 (H : SoundLeaves) : Box.Clear ⟨268435456,536870912,0,107374182,0,268435456,402653184,805306368⟩ :=
(Box.splitK ⟨268435456,536870912,0,107374182,0,268435456,402653184,805306368⟩
(Box.splitP ⟨268435456,536870912,0,107374182,0,268435456,402653184,603979776⟩
(Box.splitA ⟨268435456,536870912,0,53687091,0,268435456,402653184,603979776⟩
(Box.splitJ ⟨268435456,402653184,0,53687091,0,268435456,402653184,603979776⟩
(check_sound H case72 _ case72_ok)
(Box.splitK ⟨268435456,402653184,0,53687091,134217728,268435456,402653184,603979776⟩
(check_sound H case73 _ case73_ok)
(check_sound H case74 _ case74_ok)))
(Box.splitJ ⟨402653184,536870912,0,53687091,0,268435456,402653184,603979776⟩
(check_sound H case75 _ case75_ok)
(Box.splitK ⟨402653184,536870912,0,53687091,134217728,268435456,402653184,603979776⟩
(check_sound H case76 _ case76_ok)
(check_sound H case77 _ case77_ok))))
(check_sound H case78 _ case78_ok))
(Box.splitP ⟨268435456,536870912,0,107374182,0,268435456,603979776,805306368⟩
(Box.splitA ⟨268435456,536870912,0,53687091,0,268435456,603979776,805306368⟩
(check_sound H case79 _ case79_ok)
(Box.splitJ ⟨402653184,536870912,0,53687091,0,268435456,603979776,805306368⟩
(check_sound H case80 _ case80_ok)
(check_sound H case81 _ case81_ok)))
(check_sound H case82 _ case82_ok)))

lemma part7 (H : SoundLeaves) : Box.Clear ⟨268435456,536870912,0,107374182,268435456,536870912,402653184,603979776⟩ :=
(Box.splitP ⟨268435456,536870912,0,107374182,268435456,536870912,402653184,603979776⟩
(Box.splitA ⟨268435456,536870912,0,53687091,268435456,536870912,402653184,603979776⟩
(Box.splitJ ⟨268435456,402653184,0,53687091,268435456,536870912,402653184,603979776⟩
(Box.splitK ⟨268435456,402653184,0,53687091,268435456,402653184,402653184,603979776⟩
(check_sound H case83 _ case83_ok)
(Box.splitP ⟨268435456,402653184,0,53687091,268435456,402653184,503316480,603979776⟩
(check_sound H case84 _ case84_ok)
(check_sound H case85 _ case85_ok)))
(Box.splitK ⟨268435456,402653184,0,53687091,402653184,536870912,402653184,603979776⟩
(Box.splitP ⟨268435456,402653184,0,53687091,402653184,536870912,402653184,503316480⟩
(check_sound H case86 _ case86_ok)
(check_sound H case87 _ case87_ok))
(Box.splitP ⟨268435456,402653184,0,53687091,402653184,536870912,503316480,603979776⟩
(check_sound H case88 _ case88_ok)
(check_sound H case89 _ case89_ok))))
(Box.splitJ ⟨402653184,536870912,0,53687091,268435456,536870912,402653184,603979776⟩
(Box.splitK ⟨402653184,536870912,0,53687091,268435456,402653184,402653184,603979776⟩
(check_sound H case90 _ case90_ok)
(Box.splitP ⟨402653184,536870912,0,53687091,268435456,402653184,503316480,603979776⟩
(check_sound H case91 _ case91_ok)
(check_sound H case92 _ case92_ok)))
(Box.splitK ⟨402653184,536870912,0,53687091,402653184,536870912,402653184,603979776⟩
(check_sound H case93 _ case93_ok)
(Box.splitP ⟨402653184,536870912,0,53687091,402653184,536870912,503316480,603979776⟩
(check_sound H case94 _ case94_ok)
(check_sound H case95 _ case95_ok)))))
(Box.splitA ⟨268435456,536870912,53687091,107374182,268435456,536870912,402653184,603979776⟩
(check_sound H case96 _ case96_ok)
(check_sound H case97 _ case97_ok)))

lemma part8 (H : SoundLeaves) : Box.Clear ⟨268435456,536870912,0,107374182,268435456,536870912,603979776,805306368⟩ :=
(Box.splitP ⟨268435456,536870912,0,107374182,268435456,536870912,603979776,805306368⟩
(Box.splitA ⟨268435456,536870912,0,53687091,268435456,536870912,603979776,805306368⟩
(Box.splitJ ⟨268435456,402653184,0,53687091,268435456,536870912,603979776,805306368⟩
(check_sound H case98 _ case98_ok)
(check_sound H case99 _ case99_ok))
(Box.splitJ ⟨402653184,536870912,0,53687091,268435456,536870912,603979776,805306368⟩
(Box.splitK ⟨402653184,536870912,0,53687091,268435456,402653184,603979776,805306368⟩
(check_sound H case100 _ case100_ok)
(check_sound H case101 _ case101_ok))
(check_sound H case102 _ case102_ok)))
(check_sound H case103 _ case103_ok))

lemma part9 (H : SoundLeaves) : Box.Clear ⟨0,536870912,107374182,214748365,0,536870912,402653184,805306368⟩ :=
(Box.splitA ⟨0,536870912,107374182,214748365,0,536870912,402653184,805306368⟩
(Box.splitJ ⟨0,268435456,107374182,214748365,0,536870912,402653184,805306368⟩
(check_sound H case104 _ case104_ok)
(check_sound H case105 _ case105_ok))
(Box.splitJ ⟨268435456,536870912,107374182,214748365,0,536870912,402653184,805306368⟩
(check_sound H case106 _ case106_ok)
(Box.splitK ⟨268435456,536870912,107374182,214748365,268435456,536870912,402653184,805306368⟩
(Box.splitP ⟨268435456,536870912,107374182,214748365,268435456,536870912,402653184,603979776⟩
(check_sound H case107 _ case107_ok)
(check_sound H case108 _ case108_ok))
(check_sound H case109 _ case109_ok))))

lemma part10 (H : SoundLeaves) : Box.Clear ⟨0,536870912,0,214748365,536870912,1073741824,0,402653184⟩ :=
(Box.splitP ⟨0,536870912,0,214748365,536870912,1073741824,0,402653184⟩
(Box.splitA ⟨0,536870912,0,107374182,536870912,1073741824,0,402653184⟩
(Box.splitJ ⟨0,268435456,0,107374182,536870912,1073741824,0,402653184⟩
(Box.splitK ⟨0,268435456,0,107374182,536870912,805306368,0,402653184⟩
(check_sound H case110 _ case110_ok)
(Box.splitP ⟨0,268435456,0,107374182,536870912,805306368,201326592,402653184⟩
(Box.splitA ⟨0,268435456,0,53687091,536870912,805306368,201326592,402653184⟩
(Box.splitJ ⟨0,134217728,0,53687091,536870912,805306368,201326592,402653184⟩
(Box.splitK ⟨0,134217728,0,53687091,536870912,671088640,201326592,402653184⟩
(check_sound H case111 _ case111_ok)
(check_sound H case112 _ case112_ok))
(check_sound H case113 _ case113_ok))
(check_sound H case114 _ case114_ok))
(Box.splitA ⟨0,268435456,53687091,107374182,536870912,805306368,201326592,402653184⟩
(check_sound H case115 _ case115_ok)
(check_sound H case116 _ case116_ok))))
(Box.splitK ⟨0,268435456,0,107374182,805306368,1073741824,0,402653184⟩
(check_sound H case117 _ case117_ok)
(check_sound H case118 _ case118_ok)))
(check_sound H case119 _ case119_ok))
(Box.splitA ⟨0,536870912,107374182,214748365,536870912,1073741824,0,402653184⟩
(Box.splitJ ⟨0,268435456,107374182,214748365,536870912,1073741824,0,402653184⟩
(Box.splitK ⟨0,268435456,107374182,214748365,536870912,805306368,0,402653184⟩
(check_sound H case120 _ case120_ok)
(Box.splitP ⟨0,268435456,107374182,214748365,536870912,805306368,201326592,402653184⟩
(check_sound H case121 _ case121_ok)
(check_sound H case122 _ case122_ok)))
(check_sound H case123 _ case123_ok))
(check_sound H case124 _ case124_ok)))

lemma part11 (H : SoundLeaves) : Box.Clear ⟨0,268435456,0,107374182,536870912,1073741824,402653184,805306368⟩ :=
(Box.splitJ ⟨0,268435456,0,107374182,536870912,1073741824,402653184,805306368⟩
(Box.splitK ⟨0,268435456,0,107374182,536870912,805306368,402653184,805306368⟩
(Box.splitP ⟨0,268435456,0,107374182,536870912,805306368,402653184,603979776⟩
(Box.splitA ⟨0,268435456,0,53687091,536870912,805306368,402653184,603979776⟩
(Box.splitJ ⟨0,134217728,0,53687091,536870912,805306368,402653184,603979776⟩
(Box.splitK ⟨0,134217728,0,53687091,536870912,671088640,402653184,603979776⟩
(Box.splitP ⟨0,134217728,0,53687091,536870912,671088640,402653184,503316480⟩
(Box.splitA ⟨0,134217728,0,26843545,536870912,671088640,402653184,503316480⟩
(check_sound H case125 _ case125_ok)
(check_sound H case126 _ case126_ok))
(check_sound H case127 _ case127_ok))
(check_sound H case128 _ case128_ok))
(check_sound H case129 _ case129_ok))
(Box.splitJ ⟨134217728,268435456,0,53687091,536870912,805306368,402653184,603979776⟩
(Box.splitK ⟨134217728,268435456,0,53687091,536870912,671088640,402653184,603979776⟩
(Box.splitP ⟨134217728,268435456,0,53687091,536870912,671088640,402653184,503316480⟩
(check_sound H case130 _ case130_ok)
(check_sound H case131 _ case131_ok))
(check_sound H case132 _ case132_ok))
(check_sound H case133 _ case133_ok)))
(Box.splitA ⟨0,268435456,53687091,107374182,536870912,805306368,402653184,603979776⟩
(check_sound H case134 _ case134_ok)
(check_sound H case135 _ case135_ok)))
(check_sound H case136 _ case136_ok))
(Box.splitK ⟨0,268435456,0,107374182,805306368,1073741824,402653184,805306368⟩
(Box.splitP ⟨0,268435456,0,107374182,805306368,1073741824,402653184,603979776⟩
(check_sound H case137 _ case137_ok)
(check_sound H case138 _ case138_ok))
(check_sound H case139 _ case139_ok)))

lemma part12 (H : SoundLeaves) : Box.Clear ⟨268435456,536870912,0,107374182,536870912,1073741824,402653184,805306368⟩ :=
(Box.splitJ ⟨268435456,536870912,0,107374182,536870912,1073741824,402653184,805306368⟩
(Box.splitK ⟨268435456,536870912,0,107374182,536870912,805306368,402653184,805306368⟩
(Box.splitP ⟨268435456,536870912,0,107374182,536870912,805306368,402653184,603979776⟩
(Box.splitA ⟨268435456,536870912,0,53687091,536870912,805306368,402653184,603979776⟩
(Box.splitJ ⟨268435456,402653184,0,53687091,536870912,805306368,402653184,603979776⟩
(check_sound H case140 _ case140_ok)
(check_sound H case141 _ case141_ok))
(check_sound H case142 _ case142_ok))
(Box.splitA ⟨268435456,536870912,53687091,107374182,536870912,805306368,402653184,603979776⟩
(check_sound H case143 _ case143_ok)
(check_sound H case144 _ case144_ok)))
(Box.splitP ⟨268435456,536870912,0,107374182,536870912,805306368,603979776,805306368⟩
(check_sound H case145 _ case145_ok)
(check_sound H case146 _ case146_ok)))
(Box.splitK ⟨268435456,536870912,0,107374182,805306368,1073741824,402653184,805306368⟩
(check_sound H case147 _ case147_ok)
(check_sound H case148 _ case148_ok)))

lemma part13 (H : SoundLeaves) : Box.Clear ⟨0,536870912,107374182,214748365,536870912,1073741824,402653184,805306368⟩ :=
(Box.splitA ⟨0,536870912,107374182,214748365,536870912,1073741824,402653184,805306368⟩
(check_sound H case149 _ case149_ok)
(check_sound H case150 _ case150_ok))

lemma part14 (H : SoundLeaves) : Box.Clear ⟨536870912,1073741824,0,214748365,0,536870912,0,402653184⟩ :=
(Box.splitP ⟨536870912,1073741824,0,214748365,0,536870912,0,402653184⟩
(Box.splitA ⟨536870912,1073741824,0,107374182,0,536870912,0,402653184⟩
(Box.splitJ ⟨536870912,805306368,0,107374182,0,536870912,0,402653184⟩
(check_sound H case151 _ case151_ok)
(check_sound H case152 _ case152_ok))
(Box.splitJ ⟨805306368,1073741824,0,107374182,0,536870912,0,402653184⟩
(Box.splitK ⟨805306368,1073741824,0,107374182,0,268435456,0,402653184⟩
(check_sound H case153 _ case153_ok)
(check_sound H case154 _ case154_ok))
(check_sound H case155 _ case155_ok)))
(Box.splitA ⟨536870912,1073741824,107374182,214748365,0,536870912,0,402653184⟩
(check_sound H case156 _ case156_ok)
(check_sound H case157 _ case157_ok)))

lemma part15 (H : SoundLeaves) : Box.Clear ⟨536870912,805306368,0,107374182,0,268435456,402653184,805306368⟩ :=
(Box.splitK ⟨536870912,805306368,0,107374182,0,268435456,402653184,805306368⟩
(Box.splitP ⟨536870912,805306368,0,107374182,0,268435456,402653184,603979776⟩
(Box.splitA ⟨536870912,805306368,0,53687091,0,268435456,402653184,603979776⟩
(Box.splitJ ⟨536870912,671088640,0,53687091,0,268435456,402653184,603979776⟩
(check_sound H case158 _ case158_ok)
(Box.splitK ⟨536870912,671088640,0,53687091,134217728,268435456,402653184,603979776⟩
(check_sound H case159 _ case159_ok)
(check_sound H case160 _ case160_ok)))
(Box.splitJ ⟨671088640,805306368,0,53687091,0,268435456,402653184,603979776⟩
(check_sound H case161 _ case161_ok)
(Box.splitK ⟨671088640,805306368,0,53687091,134217728,268435456,402653184,603979776⟩
(Box.splitP ⟨671088640,805306368,0,53687091,134217728,268435456,402653184,503316480⟩
(check_sound H case162 _ case162_ok)
(check_sound H case163 _ case163_ok))
(Box.splitP ⟨671088640,805306368,0,53687091,134217728,268435456,503316480,603979776⟩
(check_sound H case164 _ case164_ok)
(check_sound H case165 _ case165_ok)))))
(check_sound H case166 _ case166_ok))
(Box.splitP ⟨536870912,805306368,0,107374182,0,268435456,603979776,805306368⟩
(Box.splitA ⟨536870912,805306368,0,53687091,0,268435456,603979776,805306368⟩
(Box.splitJ ⟨536870912,671088640,0,53687091,0,268435456,603979776,805306368⟩
(check_sound H case167 _ case167_ok)
(Box.splitK ⟨536870912,671088640,0,53687091,134217728,268435456,603979776,805306368⟩
(check_sound H case168 _ case168_ok)
(check_sound H case169 _ case169_ok)))
(Box.splitJ ⟨671088640,805306368,0,53687091,0,268435456,603979776,805306368⟩
(check_sound H case170 _ case170_ok)
(Box.splitK ⟨671088640,805306368,0,53687091,134217728,268435456,603979776,805306368⟩
(Box.splitP ⟨671088640,805306368,0,53687091,134217728,268435456,603979776,704643072⟩
(check_sound H case171 _ case171_ok)
(check_sound H case172 _ case172_ok))
(check_sound H case173 _ case173_ok))))
(check_sound H case174 _ case174_ok)))

lemma part16 (H : SoundLeaves) : Box.Clear ⟨536870912,805306368,0,53687091,268435456,536870912,402653184,603979776⟩ :=
(Box.splitA ⟨536870912,805306368,0,53687091,268435456,536870912,402653184,603979776⟩
(Box.splitJ ⟨536870912,671088640,0,53687091,268435456,536870912,402653184,603979776⟩
(Box.splitK ⟨536870912,671088640,0,53687091,268435456,402653184,402653184,603979776⟩
(Box.splitP ⟨536870912,671088640,0,53687091,268435456,402653184,402653184,503316480⟩
(check_sound H case175 _ case175_ok)
(check_sound H case176 _ case176_ok))
(Box.splitP ⟨536870912,671088640,0,53687091,268435456,402653184,503316480,603979776⟩
(Box.splitA ⟨536870912,671088640,0,26843545,268435456,402653184,503316480,603979776⟩
(check_sound H case177 _ case177_ok)
(check_sound H case178 _ case178_ok))
(check_sound H case179 _ case179_ok)))
(Box.splitK ⟨536870912,671088640,0,53687091,402653184,536870912,402653184,603979776⟩
(check_sound H case180 _ case180_ok)
(Box.splitP ⟨536870912,671088640,0,53687091,402653184,536870912,503316480,603979776⟩
(check_sound H case181 _ case181_ok)
(check_sound H case182 _ case182_ok))))
(Box.splitJ ⟨671088640,805306368,0,53687091,268435456,536870912,402653184,603979776⟩
(Box.splitK ⟨671088640,805306368,0,53687091,268435456,402653184,402653184,603979776⟩
(Box.splitP ⟨671088640,805306368,0,53687091,268435456,402653184,402653184,503316480⟩
(check_sound H case183 _ case183_ok)
(check_sound H case184 _ case184_ok))
(Box.splitP ⟨671088640,805306368,0,53687091,268435456,402653184,503316480,603979776⟩
(Box.splitA ⟨671088640,805306368,0,26843545,268435456,402653184,503316480,603979776⟩
(check_sound H case185 _ case185_ok)
(Box.splitJ ⟨738197504,805306368,0,26843545,268435456,402653184,503316480,603979776⟩
(check_sound H case186 _ case186_ok)
(check_sound H case187 _ case187_ok)))
(check_sound H case188 _ case188_ok)))
(Box.splitK ⟨671088640,805306368,0,53687091,402653184,536870912,402653184,603979776⟩
(check_sound H case189 _ case189_ok)
(Box.splitP ⟨671088640,805306368,0,53687091,402653184,536870912,503316480,603979776⟩
(Box.splitA ⟨671088640,805306368,0,26843545,402653184,536870912,503316480,603979776⟩
(check_sound H case190 _ case190_ok)
(check_sound H case191 _ case191_ok))
(check_sound H case192 _ case192_ok)))))

lemma part17 (H : SoundLeaves) : Box.Clear ⟨536870912,805306368,53687091,107374182,268435456,536870912,402653184,603979776⟩ :=
(Box.splitA ⟨536870912,805306368,53687091,107374182,268435456,536870912,402653184,603979776⟩
(check_sound H case193 _ case193_ok)
(Box.splitJ ⟨671088640,805306368,53687091,107374182,268435456,536870912,402653184,603979776⟩
(check_sound H case194 _ case194_ok)
(check_sound H case195 _ case195_ok)))

lemma part18 (H : SoundLeaves) : Box.Clear ⟨536870912,805306368,0,107374182,268435456,536870912,603979776,805306368⟩ :=
(Box.splitP ⟨536870912,805306368,0,107374182,268435456,536870912,603979776,805306368⟩
(Box.splitA ⟨536870912,805306368,0,53687091,268435456,536870912,603979776,805306368⟩
(Box.splitJ ⟨536870912,671088640,0,53687091,268435456,536870912,603979776,805306368⟩
(Box.splitK ⟨536870912,671088640,0,53687091,268435456,402653184,603979776,805306368⟩
(check_sound H case196 _ case196_ok)
(check_sound H case197 _ case197_ok))
(check_sound H case198 _ case198_ok))
(Box.splitJ ⟨671088640,805306368,0,53687091,268435456,536870912,603979776,805306368⟩
(Box.splitK ⟨671088640,805306368,0,53687091,268435456,402653184,603979776,805306368⟩
(Box.splitP ⟨671088640,805306368,0,53687091,268435456,402653184,603979776,704643072⟩
(check_sound H case199 _ case199_ok)
(check_sound H case200 _ case200_ok))
(check_sound H case201 _ case201_ok))
(check_sound H case202 _ case202_ok)))
(check_sound H case203 _ case203_ok))

lemma part19 (H : SoundLeaves) : Box.Clear ⟨805306368,1073741824,0,107374182,0,268435456,402653184,603979776⟩ :=
(Box.splitP ⟨805306368,1073741824,0,107374182,0,268435456,402653184,603979776⟩
(Box.splitA ⟨805306368,1073741824,0,53687091,0,268435456,402653184,603979776⟩
(Box.splitJ ⟨805306368,939524096,0,53687091,0,268435456,402653184,603979776⟩
(Box.splitK ⟨805306368,939524096,0,53687091,0,134217728,402653184,603979776⟩
(check_sound H case204 _ case204_ok)
(check_sound H case205 _ case205_ok))
(Box.splitK ⟨805306368,939524096,0,53687091,134217728,268435456,402653184,603979776⟩
(Box.splitP ⟨805306368,939524096,0,53687091,134217728,268435456,402653184,503316480⟩
(check_sound H case206 _ case206_ok)
(check_sound H case207 _ case207_ok))
(Box.splitP ⟨805306368,939524096,0,53687091,134217728,268435456,503316480,603979776⟩
(Box.splitA ⟨805306368,939524096,0,26843545,134217728,268435456,503316480,603979776⟩
(check_sound H case208 _ case208_ok)
(check_sound H case209 _ case209_ok))
(check_sound H case210 _ case210_ok))))
(Box.splitJ ⟨939524096,1073741824,0,53687091,0,268435456,402653184,603979776⟩
(Box.splitK ⟨939524096,1073741824,0,53687091,0,134217728,402653184,603979776⟩
(check_sound H case211 _ case211_ok)
(check_sound H case212 _ case212_ok))
(Box.splitK ⟨939524096,1073741824,0,53687091,134217728,268435456,402653184,603979776⟩
(Box.splitP ⟨939524096,1073741824,0,53687091,134217728,268435456,402653184,503316480⟩
(Box.splitA ⟨939524096,1073741824,0,26843545,134217728,268435456,402653184,503316480⟩
(check_sound H case213 _ case213_ok)
(check_sound H case214 _ case214_ok))
(check_sound H case215 _ case215_ok))
(Box.splitP ⟨939524096,1073741824,0,53687091,134217728,268435456,503316480,603979776⟩
(Box.splitA ⟨939524096,1073741824,0,26843545,134217728,268435456,503316480,603979776⟩
(check_sound H case216 _ case216_ok)
(check_sound H case217 _ case217_ok))
(check_sound H case218 _ case218_ok)))))
(check_sound H case219 _ case219_ok))

lemma part20 (H : SoundLeaves) : Box.Clear ⟨805306368,1073741824,0,107374182,0,268435456,603979776,805306368⟩ :=
(Box.splitP ⟨805306368,1073741824,0,107374182,0,268435456,603979776,805306368⟩
(Box.splitA ⟨805306368,1073741824,0,53687091,0,268435456,603979776,805306368⟩
(Box.splitJ ⟨805306368,939524096,0,53687091,0,268435456,603979776,805306368⟩
(check_sound H case220 _ case220_ok)
(Box.splitK ⟨805306368,939524096,0,53687091,134217728,268435456,603979776,805306368⟩
(Box.splitP ⟨805306368,939524096,0,53687091,134217728,268435456,603979776,704643072⟩
(check_sound H case221 _ case221_ok)
(check_sound H case222 _ case222_ok))
(check_sound H case223 _ case223_ok)))
(Box.splitJ ⟨939524096,1073741824,0,53687091,0,268435456,603979776,805306368⟩
(check_sound H case224 _ case224_ok)
(Box.splitK ⟨939524096,1073741824,0,53687091,134217728,268435456,603979776,805306368⟩
(Box.splitP ⟨939524096,1073741824,0,53687091,134217728,268435456,603979776,704643072⟩
(Box.splitA ⟨939524096,1073741824,0,26843545,134217728,268435456,603979776,704643072⟩
(check_sound H case225 _ case225_ok)
(check_sound H case226 _ case226_ok))
(check_sound H case227 _ case227_ok))
(check_sound H case228 _ case228_ok))))
(check_sound H case229 _ case229_ok))

lemma part21 (H : SoundLeaves) : Box.Clear ⟨805306368,939524096,0,53687091,268435456,536870912,402653184,603979776⟩ :=
(Box.splitJ ⟨805306368,939524096,0,53687091,268435456,536870912,402653184,603979776⟩
(Box.splitK ⟨805306368,939524096,0,53687091,268435456,402653184,402653184,603979776⟩
(Box.splitP ⟨805306368,939524096,0,53687091,268435456,402653184,402653184,503316480⟩
(check_sound H case230 _ case230_ok)
(check_sound H case231 _ case231_ok))
(Box.splitP ⟨805306368,939524096,0,53687091,268435456,402653184,503316480,603979776⟩
(Box.splitA ⟨805306368,939524096,0,26843545,268435456,402653184,503316480,603979776⟩
(Box.splitJ ⟨805306368,872415232,0,26843545,268435456,402653184,503316480,603979776⟩
(check_sound H case232 _ case232_ok)
(check_sound H case233 _ case233_ok))
(Box.splitJ ⟨872415232,939524096,0,26843545,268435456,402653184,503316480,603979776⟩
(check_sound H case234 _ case234_ok)
(Box.splitK ⟨872415232,939524096,0,26843545,335544320,402653184,503316480,603979776⟩
(Box.splitP ⟨872415232,939524096,0,26843545,335544320,402653184,503316480,553648128⟩
(check_sound H case235 _ case235_ok)
(check_sound H case236 _ case236_ok))
(check_sound H case237 _ case237_ok))))
(check_sound H case238 _ case238_ok)))
(Box.splitK ⟨805306368,939524096,0,53687091,402653184,536870912,402653184,603979776⟩
(check_sound H case239 _ case239_ok)
(Box.splitP ⟨805306368,939524096,0,53687091,402653184,536870912,503316480,603979776⟩
(Box.splitA ⟨805306368,939524096,0,26843545,402653184,536870912,503316480,603979776⟩
(check_sound H case240 _ case240_ok)
(Box.splitJ ⟨872415232,939524096,0,26843545,402653184,536870912,503316480,603979776⟩
(check_sound H case241 _ case241_ok)
(check_sound H case242 _ case242_ok)))
(check_sound H case243 _ case243_ok))))

lemma part22 (H : SoundLeaves) : Box.Clear ⟨939524096,1073741824,0,53687091,268435456,402653184,402653184,603979776⟩ :=
(Box.splitK ⟨939524096,1073741824,0,53687091,268435456,402653184,402653184,603979776⟩
(Box.splitP ⟨939524096,1073741824,0,53687091,268435456,402653184,402653184,503316480⟩
(Box.splitA ⟨939524096,1073741824,0,26843545,268435456,402653184,402653184,503316480⟩
(check_sound H case244 _ case244_ok)
(check_sound H case245 _ case245_ok))
(check_sound H case246 _ case246_ok))
(Box.splitP ⟨939524096,1073741824,0,53687091,268435456,402653184,503316480,603979776⟩
(Box.splitA ⟨939524096,1073741824,0,26843545,268435456,402653184,503316480,603979776⟩
(Box.splitJ ⟨939524096,1006632960,0,26843545,268435456,402653184,503316480,603979776⟩
(Box.splitK ⟨939524096,1006632960,0,26843545,268435456,335544320,503316480,603979776⟩
(check_sound H case247 _ case247_ok)
(check_sound H case248 _ case248_ok))
(Box.splitK ⟨939524096,1006632960,0,26843545,335544320,402653184,503316480,603979776⟩
(Box.splitP ⟨939524096,1006632960,0,26843545,335544320,402653184,503316480,553648128⟩
(check_sound H case249 _ case249_ok)
(check_sound H case250 _ case250_ok))
(check_sound H case251 _ case251_ok)))
(Box.splitJ ⟨1006632960,1073741824,0,26843545,268435456,402653184,503316480,603979776⟩
(Box.splitK ⟨1006632960,1073741824,0,26843545,268435456,335544320,503316480,603979776⟩
(Box.splitP ⟨1006632960,1073741824,0,26843545,268435456,335544320,503316480,553648128⟩
(check_sound H case252 _ case252_ok)
(check_sound H case253 _ case253_ok))
(check_sound H case254 _ case254_ok))
(Box.splitK ⟨1006632960,1073741824,0,26843545,335544320,402653184,503316480,603979776⟩
(Box.splitP ⟨1006632960,1073741824,0,26843545,335544320,402653184,503316480,553648128⟩
(Box.splitA ⟨1006632960,1073741824,0,13421772,335544320,402653184,503316480,553648128⟩
(check_sound H case255 _ case255_ok)
(check_sound H case256 _ case256_ok))
(check_sound H case257 _ case257_ok))
(check_sound H case258 _ case258_ok))))
(check_sound H case259 _ case259_ok)))

lemma part23 (H : SoundLeaves) : Box.Clear ⟨939524096,1073741824,0,53687091,402653184,536870912,402653184,603979776⟩ :=
(Box.splitK ⟨939524096,1073741824,0,53687091,402653184,536870912,402653184,603979776⟩
(check_sound H case260 _ case260_ok)
(Box.splitP ⟨939524096,1073741824,0,53687091,402653184,536870912,503316480,603979776⟩
(Box.splitA ⟨939524096,1073741824,0,26843545,402653184,536870912,503316480,603979776⟩
(Box.splitJ ⟨939524096,1006632960,0,26843545,402653184,536870912,503316480,603979776⟩
(check_sound H case261 _ case261_ok)
(check_sound H case262 _ case262_ok))
(Box.splitJ ⟨1006632960,1073741824,0,26843545,402653184,536870912,503316480,603979776⟩
(Box.splitK ⟨1006632960,1073741824,0,26843545,402653184,469762048,503316480,603979776⟩
(check_sound H case263 _ case263_ok)
(check_sound H case264 _ case264_ok))
(check_sound H case265 _ case265_ok)))
(check_sound H case266 _ case266_ok)))

lemma part24 (H : SoundLeaves) : Box.Clear ⟨805306368,1073741824,53687091,107374182,268435456,536870912,402653184,603979776⟩ :=
(Box.splitA ⟨805306368,1073741824,53687091,107374182,268435456,536870912,402653184,603979776⟩
(Box.splitJ ⟨805306368,939524096,53687091,107374182,268435456,536870912,402653184,603979776⟩
(check_sound H case267 _ case267_ok)
(check_sound H case268 _ case268_ok))
(Box.splitJ ⟨939524096,1073741824,53687091,107374182,268435456,536870912,402653184,603979776⟩
(check_sound H case269 _ case269_ok)
(check_sound H case270 _ case270_ok)))

lemma part25 (H : SoundLeaves) : Box.Clear ⟨805306368,1073741824,0,107374182,268435456,536870912,603979776,805306368⟩ :=
(Box.splitP ⟨805306368,1073741824,0,107374182,268435456,536870912,603979776,805306368⟩
(Box.splitA ⟨805306368,1073741824,0,53687091,268435456,536870912,603979776,805306368⟩
(Box.splitJ ⟨805306368,939524096,0,53687091,268435456,536870912,603979776,805306368⟩
(Box.splitK ⟨805306368,939524096,0,53687091,268435456,402653184,603979776,805306368⟩
(Box.splitP ⟨805306368,939524096,0,53687091,268435456,402653184,603979776,704643072⟩
(Box.splitA ⟨805306368,939524096,0,26843545,268435456,402653184,603979776,704643072⟩
(check_sound H case271 _ case271_ok)
(check_sound H case272 _ case272_ok))
(check_sound H case273 _ case273_ok))
(check_sound H case274 _ case274_ok))
(Box.splitK ⟨805306368,939524096,0,53687091,402653184,536870912,603979776,805306368⟩
(check_sound H case275 _ case275_ok)
(check_sound H case276 _ case276_ok)))
(Box.splitJ ⟨939524096,1073741824,0,53687091,268435456,536870912,603979776,805306368⟩
(Box.splitK ⟨939524096,1073741824,0,53687091,268435456,402653184,603979776,805306368⟩
(Box.splitP ⟨939524096,1073741824,0,53687091,268435456,402653184,603979776,704643072⟩
(Box.splitA ⟨939524096,1073741824,0,26843545,268435456,402653184,603979776,704643072⟩
(check_sound H case277 _ case277_ok)
(check_sound H case278 _ case278_ok))
(check_sound H case279 _ case279_ok))
(check_sound H case280 _ case280_ok))
(Box.splitK ⟨939524096,1073741824,0,53687091,402653184,536870912,603979776,805306368⟩
(check_sound H case281 _ case281_ok)
(check_sound H case282 _ case282_ok))))
(check_sound H case283 _ case283_ok))

lemma part26 (H : SoundLeaves) : Box.Clear ⟨536870912,1073741824,107374182,214748365,0,536870912,402653184,805306368⟩ :=
(Box.splitA ⟨536870912,1073741824,107374182,214748365,0,536870912,402653184,805306368⟩
(Box.splitJ ⟨536870912,805306368,107374182,214748365,0,536870912,402653184,805306368⟩
(check_sound H case284 _ case284_ok)
(Box.splitK ⟨536870912,805306368,107374182,214748365,268435456,536870912,402653184,805306368⟩
(Box.splitP ⟨536870912,805306368,107374182,214748365,268435456,536870912,402653184,603979776⟩
(check_sound H case285 _ case285_ok)
(check_sound H case286 _ case286_ok))
(check_sound H case287 _ case287_ok)))
(Box.splitJ ⟨805306368,1073741824,107374182,214748365,0,536870912,402653184,805306368⟩
(check_sound H case288 _ case288_ok)
(Box.splitK ⟨805306368,1073741824,107374182,214748365,268435456,536870912,402653184,805306368⟩
(check_sound H case289 _ case289_ok)
(check_sound H case290 _ case290_ok))))

lemma part27 (H : SoundLeaves) : Box.Clear ⟨536870912,1073741824,0,214748365,536870912,1073741824,0,402653184⟩ :=
(Box.splitP ⟨536870912,1073741824,0,214748365,536870912,1073741824,0,402653184⟩
(check_sound H case291 _ case291_ok)
(check_sound H case292 _ case292_ok))

lemma part28 (H : SoundLeaves) : Box.Clear ⟨536870912,1073741824,0,214748365,536870912,1073741824,402653184,805306368⟩ :=
(Box.splitP ⟨536870912,1073741824,0,214748365,536870912,1073741824,402653184,805306368⟩
(Box.splitA ⟨536870912,1073741824,0,107374182,536870912,1073741824,402653184,805306368⟩
(Box.splitJ ⟨536870912,805306368,0,107374182,536870912,1073741824,402653184,805306368⟩
(Box.splitK ⟨536870912,805306368,0,107374182,536870912,805306368,402653184,805306368⟩
(Box.splitP ⟨536870912,805306368,0,107374182,536870912,805306368,402653184,603979776⟩
(Box.splitA ⟨536870912,805306368,0,53687091,536870912,805306368,402653184,603979776⟩
(check_sound H case293 _ case293_ok)
(check_sound H case294 _ case294_ok))
(check_sound H case295 _ case295_ok))
(Box.splitP ⟨536870912,805306368,0,107374182,536870912,805306368,603979776,805306368⟩
(check_sound H case296 _ case296_ok)
(check_sound H case297 _ case297_ok)))
(check_sound H case298 _ case298_ok))
(Box.splitJ ⟨805306368,1073741824,0,107374182,536870912,1073741824,402653184,805306368⟩
(Box.splitK ⟨805306368,1073741824,0,107374182,536870912,805306368,402653184,805306368⟩
(Box.splitP ⟨805306368,1073741824,0,107374182,536870912,805306368,402653184,603979776⟩
(Box.splitA ⟨805306368,1073741824,0,53687091,536870912,805306368,402653184,603979776⟩
(check_sound H case299 _ case299_ok)
(check_sound H case300 _ case300_ok))
(check_sound H case301 _ case301_ok))
(Box.splitP ⟨805306368,1073741824,0,107374182,536870912,805306368,603979776,805306368⟩
(Box.splitA ⟨805306368,1073741824,0,53687091,536870912,805306368,603979776,805306368⟩
(check_sound H case302 _ case302_ok)
(check_sound H case303 _ case303_ok))
(check_sound H case304 _ case304_ok)))
(check_sound H case305 _ case305_ok)))
(Box.splitA ⟨536870912,1073741824,107374182,214748365,536870912,1073741824,402653184,805306368⟩
(check_sound H case306 _ case306_ok)
(check_sound H case307 _ case307_ok)))

lemma part29 (H : SoundLeaves) : Box.Clear ⟨0,1073741824,214748365,429496730,0,1073741824,0,805306368⟩ :=
(Box.splitA ⟨0,1073741824,214748365,429496730,0,1073741824,0,805306368⟩
(Box.splitJ ⟨0,536870912,214748365,429496730,0,1073741824,0,805306368⟩
(Box.splitK ⟨0,536870912,214748365,429496730,0,536870912,0,805306368⟩
(Box.splitP ⟨0,536870912,214748365,429496730,0,536870912,0,402653184⟩
(Box.splitA ⟨0,536870912,214748365,322122547,0,536870912,0,402653184⟩
(check_sound H case308 _ case308_ok)
(check_sound H case309 _ case309_ok))
(check_sound H case310 _ case310_ok))
(check_sound H case311 _ case311_ok))
(Box.splitK ⟨0,536870912,214748365,429496730,536870912,1073741824,0,805306368⟩
(Box.splitP ⟨0,536870912,214748365,429496730,536870912,1073741824,0,402653184⟩
(Box.splitA ⟨0,536870912,214748365,322122547,536870912,1073741824,0,402653184⟩
(check_sound H case312 _ case312_ok)
(check_sound H case313 _ case313_ok))
(check_sound H case314 _ case314_ok))
(check_sound H case315 _ case315_ok)))
(Box.splitJ ⟨536870912,1073741824,214748365,429496730,0,1073741824,0,805306368⟩
(Box.splitK ⟨536870912,1073741824,214748365,429496730,0,536870912,0,805306368⟩
(check_sound H case316 _ case316_ok)
(check_sound H case317 _ case317_ok))
(Box.splitK ⟨536870912,1073741824,214748365,429496730,536870912,1073741824,0,805306368⟩
(check_sound H case318 _ case318_ok)
(check_sound H case319 _ case319_ok))))

lemma part30 (H : SoundLeaves) : Box.Clear ⟨0,1073741824,0,429496730,0,1073741824,805306368,1610612736⟩ :=
(Box.splitP ⟨0,1073741824,0,429496730,0,1073741824,805306368,1610612736⟩
(Box.splitA ⟨0,1073741824,0,214748365,0,1073741824,805306368,1610612736⟩
(Box.splitJ ⟨0,536870912,0,214748365,0,1073741824,805306368,1610612736⟩
(Box.splitK ⟨0,536870912,0,214748365,0,536870912,805306368,1610612736⟩
(Box.splitP ⟨0,536870912,0,214748365,0,536870912,805306368,1207959552⟩
(Box.splitA ⟨0,536870912,0,107374182,0,536870912,805306368,1207959552⟩
(check_sound H case320 _ case320_ok)
(check_sound H case321 _ case321_ok))
(check_sound H case322 _ case322_ok))
(check_sound H case323 _ case323_ok))
(check_sound H case324 _ case324_ok))
(Box.splitJ ⟨536870912,1073741824,0,214748365,0,1073741824,805306368,1610612736⟩
(Box.splitK ⟨536870912,1073741824,0,214748365,0,536870912,805306368,1610612736⟩
(Box.splitP ⟨536870912,1073741824,0,214748365,0,536870912,805306368,1207959552⟩
(Box.splitA ⟨536870912,1073741824,0,107374182,0,536870912,805306368,1207959552⟩
(Box.splitJ ⟨536870912,805306368,0,107374182,0,536870912,805306368,1207959552⟩
(check_sound H case325 _ case325_ok)
(check_sound H case326 _ case326_ok))
(Box.splitJ ⟨805306368,1073741824,0,107374182,0,536870912,805306368,1207959552⟩
(Box.splitK ⟨805306368,1073741824,0,107374182,0,268435456,805306368,1207959552⟩
(check_sound H case327 _ case327_ok)
(check_sound H case328 _ case328_ok))
(check_sound H case329 _ case329_ok)))
(check_sound H case330 _ case330_ok))
(check_sound H case331 _ case331_ok))
(Box.splitK ⟨536870912,1073741824,0,214748365,536870912,1073741824,805306368,1610612736⟩
(Box.splitP ⟨536870912,1073741824,0,214748365,536870912,1073741824,805306368,1207959552⟩
(Box.splitA ⟨536870912,1073741824,0,107374182,536870912,1073741824,805306368,1207959552⟩
(check_sound H case332 _ case332_ok)
(check_sound H case333 _ case333_ok))
(check_sound H case334 _ case334_ok))
(check_sound H case335 _ case335_ok))))
(check_sound H case336 _ case336_ok))

lemma part31 (H : SoundLeaves) : Box.Clear ⟨0,1073741824,0,429496730,1073741824,2147483648,0,1610612736⟩ :=
(Box.splitK ⟨0,1073741824,0,429496730,1073741824,2147483648,0,1610612736⟩
(Box.splitP ⟨0,1073741824,0,429496730,1073741824,2147483648,0,805306368⟩
(Box.splitA ⟨0,1073741824,0,214748365,1073741824,2147483648,0,805306368⟩
(Box.splitJ ⟨0,536870912,0,214748365,1073741824,2147483648,0,805306368⟩
(Box.splitK ⟨0,536870912,0,214748365,1073741824,1610612736,0,805306368⟩
(check_sound H case337 _ case337_ok)
(Box.splitP ⟨0,536870912,0,214748365,1073741824,1610612736,402653184,805306368⟩
(Box.splitA ⟨0,536870912,0,107374182,1073741824,1610612736,402653184,805306368⟩
(check_sound H case338 _ case338_ok)
(check_sound H case339 _ case339_ok))
(check_sound H case340 _ case340_ok)))
(check_sound H case341 _ case341_ok))
(Box.splitJ ⟨536870912,1073741824,0,214748365,1073741824,2147483648,0,805306368⟩
(Box.splitK ⟨536870912,1073741824,0,214748365,1073741824,1610612736,0,805306368⟩
(check_sound H case342 _ case342_ok)
(check_sound H case343 _ case343_ok))
(check_sound H case344 _ case344_ok)))
(Box.splitA ⟨0,1073741824,214748365,429496730,1073741824,2147483648,0,805306368⟩
(check_sound H case345 _ case345_ok)
(check_sound H case346 _ case346_ok)))
(check_sound H case347 _ case347_ok))

lemma part32 (H : SoundLeaves) : Box.Clear ⟨0,1073741824,0,429496730,0,2147483648,1610612736,3221225472⟩ :=
(check_sound H case348 _ case348_ok)

lemma main (H : SoundLeaves) : Box.Clear ⟨0,1073741824,0,429496730,0,2147483648,0,3221225472⟩ :=
(Box.splitK ⟨0,1073741824,0,429496730,0,2147483648,0,3221225472⟩
(Box.splitJ ⟨0,1073741824,0,429496730,0,2147483648,0,1610612736⟩
(Box.splitK ⟨0,1073741824,0,429496730,0,1073741824,0,1610612736⟩
(Box.splitP ⟨0,1073741824,0,429496730,0,1073741824,0,805306368⟩
(Box.splitA ⟨0,1073741824,0,214748365,0,1073741824,0,805306368⟩
(Box.splitJ ⟨0,536870912,0,214748365,0,1073741824,0,805306368⟩
(Box.splitK ⟨0,536870912,0,214748365,0,536870912,0,805306368⟩
(Box.splitP ⟨0,536870912,0,214748365,0,536870912,0,402653184⟩
(part0 H)
(part1 H))
(Box.splitP ⟨0,536870912,0,214748365,0,536870912,402653184,805306368⟩
(Box.splitA ⟨0,536870912,0,107374182,0,536870912,402653184,805306368⟩
(Box.splitJ ⟨0,268435456,0,107374182,0,536870912,402653184,805306368⟩
(part2 H)
(Box.splitK ⟨0,268435456,0,107374182,268435456,536870912,402653184,805306368⟩
(Box.splitP ⟨0,268435456,0,107374182,268435456,536870912,402653184,603979776⟩
(part3 H)
(part4 H))
(part5 H)))
(Box.splitJ ⟨268435456,536870912,0,107374182,0,536870912,402653184,805306368⟩
(part6 H)
(Box.splitK ⟨268435456,536870912,0,107374182,268435456,536870912,402653184,805306368⟩
(part7 H)
(part8 H))))
(part9 H)))
(Box.splitK ⟨0,536870912,0,214748365,536870912,1073741824,0,805306368⟩
(part10 H)
(Box.splitP ⟨0,536870912,0,214748365,536870912,1073741824,402653184,805306368⟩
(Box.splitA ⟨0,536870912,0,107374182,536870912,1073741824,402653184,805306368⟩
(part11 H)
(part12 H))
(part13 H))))
(Box.splitJ ⟨536870912,1073741824,0,214748365,0,1073741824,0,805306368⟩
(Box.splitK ⟨536870912,1073741824,0,214748365,0,536870912,0,805306368⟩
(part14 H)
(Box.splitP ⟨536870912,1073741824,0,214748365,0,536870912,402653184,805306368⟩
(Box.splitA ⟨536870912,1073741824,0,107374182,0,536870912,402653184,805306368⟩
(Box.splitJ ⟨536870912,805306368,0,107374182,0,536870912,402653184,805306368⟩
(part15 H)
(Box.splitK ⟨536870912,805306368,0,107374182,268435456,536870912,402653184,805306368⟩
(Box.splitP ⟨536870912,805306368,0,107374182,268435456,536870912,402653184,603979776⟩
(part16 H)
(part17 H))
(part18 H)))
(Box.splitJ ⟨805306368,1073741824,0,107374182,0,536870912,402653184,805306368⟩
(Box.splitK ⟨805306368,1073741824,0,107374182,0,268435456,402653184,805306368⟩
(part19 H)
(part20 H))
(Box.splitK ⟨805306368,1073741824,0,107374182,268435456,536870912,402653184,805306368⟩
(Box.splitP ⟨805306368,1073741824,0,107374182,268435456,536870912,402653184,603979776⟩
(Box.splitA ⟨805306368,1073741824,0,53687091,268435456,536870912,402653184,603979776⟩
(part21 H)
(Box.splitJ ⟨939524096,1073741824,0,53687091,268435456,536870912,402653184,603979776⟩
(part22 H)
(part23 H)))
(part24 H))
(part25 H))))
(part26 H)))
(Box.splitK ⟨536870912,1073741824,0,214748365,536870912,1073741824,0,805306368⟩
(part27 H)
(part28 H))))
(part29 H))
(part30 H))
(part31 H))
(part32 H))

end CoverProof
end BerryTwo

/- Numeric -/

namespace BerryTwo

theorem good (v : Data) (h : Valid v) : v.C*v.T ≤ (1+v.a)*v.A - v.B := by
  apply le_of_not_gt
  apply CoverProof.main sound v h
  constructor
  · rw [q_zero]; exact h.a0
  · exact h.a1.trans q_sc.ge
  · rw [q_zero]; exact h.p0
  · refine h.p1.trans ?_
    norm_num [q,sc]
  · rw [q_zero]; exact h.j0
  · refine h.J2.trans ?_
    norm_num [q,sc]
  · rw [q_zero]; exact h.k0
  · refine h.k3.trans ?_
    norm_num [q,sc]

end BerryTwo

/- Physical -/

namespace BerryUniform
noncomputable section

def mass (A : Arm) : ℝ := s A + 2
lemma mass_pos (A : Arm) : 0 < mass A := by unfold mass; have := s_pos A; positivity
lemma massX (A : Arm) : s (W (D A)) = mass A := by rw [sW,sD]; unfold mass; ring
lemma massZ (A : Arm) : s (W (W A)) = mass A := by rw [sW,sW]; unfold mass; ring
lemma pX (A : Arm) : p (W (D A)) = (A.a+1)/mass A := by
  unfold p; rw [massX]; rfl
lemma pZ (A : Arm) : p (W (W A)) = (A.a+2)/mass A := by
  unfold p; rw [massZ]; change (A.a+1+1)/_ = _; ring
lemma pXm (A : Arm) : mass A*p (W (D A)) = A.a+1 := by
  rw [pX,mul_div_cancel₀ _ (mass_pos A).ne']
lemma pZm (A : Arm) : mass A*p (W (W A)) = A.a+2 := by
  rw [pZ,mul_div_cancel₀ _ (mass_pos A).ne']
lemma higherXZ (A : Arm) : Higher (W (D A)) (W (W A)) :=
  ⟨(massZ A).trans (massX A).symm,rfl⟩

namespace Physical
open BerryTwo

variable (r : ℕ) (A B : Arm) (x z : ℝ)
def dat : Data :=
  ⟨1/A.a,p A,p A*(s B-s A),mass A*(p B-p A),r*p A,x,z,
   mass A*J r (W (W A)) B,mass A*J r (W (D A)) B,mass A*cost r A (W B)⟩

lemma eqR : (dat r A B x z).R = mass A / s A := by
  change 1 + 2*(1/A.a)*p A = _
  have hs := s_pos A
  have ha := A.ha
  unfold mass p
  field_simp


lemma eqM : (dat r A B x z).a*(dat r A B x z).m = r / s A := by
  change (1/A.a)*(r*p A) = _
  have hs := s_pos A
  have ha := A.ha
  unfold p
  field_simp

lemma eqF : (dat r A B x z).f = p B / p A := by
  rw [Data.f,eqR]
  change 1+(1/A.a)*(mass A*(p B-p A))/(mass A/s A) = _
  have hs := s_pos A
  have ha := A.ha
  have hm := mass_pos A
  unfold p
  field_simp
  ring

lemma eqC : (dat r A B x z).C = p B / p (D A) := by
  rw [Data.C,eqF]
  change (1+1/A.a*p A)*(p B/p A) = _
  rw [pD]
  have hs := s_pos A
  have ha := A.ha
  unfold p
  field_simp


lemma eqG : (dat r A B x z).g = mass A / s (W B) := by
  rw [Data.g,eqR]
  change mass A/s A/(1+1/A.a*(p A*(s B-s A)+p A)) = _
  rw [sW]
  have hs := s_pos A
  have hb := s_pos B
  have ha := A.ha
  have he : 1+1/A.a*(p A*(s B-s A)+p A) = (s B+1)/s A := by
    unfold p; field_simp; ring
  rw [he]
  field_simp

lemma eqd : (dat r A B x z).d = mass A*p B-A.a := by
  change mass A*(p B-p A)+2*p A = _
  unfold mass
  linarith only [ps A]

lemma eqD : (dat r A B x z).D = mass A*p (W B)-A.a := by
  rw [Data.D,eqd,eqF,eqG]
  change _+(1-p A*(p B/p A))*_ = _
  rw [mul_div_cancel₀ _ (p_pos A).ne',sW,pW]
  have hb := s_pos B
  unfold p
  field_simp
  ring

lemma eqLam : (dat r A B x z).lam = mass A*L A-A.a-2 := by
  change p A*(1+2*(1/A.a))/(1+1/A.a*p A) = _
  have hs := s_pos A
  have ha := A.ha
  unfold mass p L
  field_simp
  ring

lemma eqShift : (dat r A B x z).shift = r/(4*mass A+2*r) := by
  rw [Data.shift,eqR,eqM]
  have hs := s_pos A
  have hm := mass_pos A
  field_simp


lemma eqK : (dat r A B x z).k*(1+(dat r A B x z).a*(dat r A B x z).j)/(dat r A B x z).R =
    B.a-A.a-p A*(s B-s A) := by
  rw [eqR]
  change mass A*(p B-p A)*(1+1/A.a*(p A*(s B-s A)))/(mass A/s A) = _
  have hs := s_pos A
  have ht := s_pos B
  have hm := mass_pos A
  have ha := A.ha
  unfold p
  field_simp
  ring

lemma eqVB : (dat r A B x z).vb = mass A ^ 2 * vCap r (W (D A)) := by
  rw [Data.vb,eqR,eqM,vCap,massX,pX]
  change (1+1/A.a)*(r*p A)/(mass A/s A+r/s A)=_
  have hs := s_pos A
  have hm := mass_pos A
  have ha := A.ha
  unfold p
  field_simp


lemma eqVT : (dat r A B x z).vt = mass A ^ 2 * vCap r (W B) := by
  rw [Data.vt,eqR,eqD,eqG,vCap]
  change (mass A/s (W B))^2*(1+1/A.a*(mass A*p (W B)-A.a))*(r*p A)/
    (mass A/s A+1/A.a*(mass A/s (W B))*(r*p A))=_
  have hs := s_pos A
  have ht := s_pos (W B)
  have hm := mass_pos A
  have ha := A.ha
  unfold p
  field_simp
  ring

lemma eqVX : (dat r A B x z).vx = r*(mass A*p (W B))/(2*mass A+r/2) := by
  rw [Data.vx,eqR,eqD,eqM]
  change (r*p A)*(1+1/A.a*(mass A*p (W B)-A.a))/(2*(mass A/s A)+r/s A/2) = _
  have hs := s_pos A
  have hm := mass_pos A
  have ha := A.ha
  unfold p
  field_simp
  ring

lemma eqVZ : (dat r A B x z).vz = r*(mass A*p (W (W A)))/(2*mass A+r/2) := by
  rw [Data.vz,eqR,eqM,pZm]
  change (r*p A)*(1+2*(1/A.a))/(2*(mass A/s A)+r/s A/2) = _
  have hs := s_pos A
  have hm := mass_pos A
  have ha := A.ha
  unfold p
  field_simp


end Physical
end
end BerryUniform

/- Domain -/

namespace BerryUniform
noncomputable section

def Short (n : ℕ) : Prop :=
  ∀ m : ℕ, m < n → ∀ A B : Arm, s A ≤ s B → p B ≤ p A →
    (m:ℝ)*p B ≤ 2 → 0 ≤ G m A B

structure Domain (m : ℕ) (η : ℝ) (A B : Arm) : Prop where
  ord : s A ≤ s B
  small : p A ≤ 2/5
  pos : 0 < η
  upper : η ≤ 1
  success : A.a+η ≤ B.a
  budget : p A*((m:ℝ)+1+(s B-s A)) ≤ 1+η

namespace Domain
variable {m : ℕ} {η : ℝ} {A B : Arm}
lemma win (h : Domain (m+1) η A B) : Domain m η A (W B) := by
  refine ⟨?_,h.small,h.pos,h.upper,h.success.trans (le_add_of_nonneg_right zero_le_one),?_⟩
  · rw [sW]; linarith only [h.ord]
  · have hb := h.budget
    rw [Nat.cast_succ] at hb
    rw [sW]
    linarith only [hb]

lemma fail (h : Domain (m+1) η A B) : Domain m η A (D B) := by
  refine ⟨?_,h.small,h.pos,h.upper,h.success,?_⟩
  · rw [sD]; linarith only [h.ord]
  · have hb := h.budget
    rw [Nat.cast_succ] at hb
    rw [sD]
    linarith only [hb]

lemma left_fail (h : Domain (m+1) η A B) (ho : s (D A) ≤ s B) : Domain m η (D A) B := by
  refine ⟨ho,(pD_lt A).le.trans h.small,h.pos,h.upper,h.success,?_⟩
  have hb := h.budget
  rw [Nat.cast_succ] at hb
  have hn : 0 ≤ (m:ℝ)+1+(s B - s (D A)) := by
    exact add_nonneg (by positivity) (sub_nonneg.mpr ho)
  refine le_trans (mul_le_mul_of_nonneg_right (pD_lt A).le hn) ?_
  rw [sD]
  linarith only [hb,p_pos A]

lemma sep (h : Domain m η A B) (hg : 0 < G m (D A) B) : s A+1 < s B := by
  by_contra! hsmall
  have hs := h.success
  unfold s at hsmall
  have hb : B.b ≤ (D A).b := by change B.b ≤ A.b+1; linarith only [hs,hsmall,h.pos]
  exact hg.not_ge (G_bad m (show (D A).a ≤ B.a by change A.a ≤ B.a; linarith only [hs,h.pos]) hb)

lemma easy (h : Domain m η A B) {n : ℕ} (ih : Short n) (hn : m+1 < n) (hp : p B ≤ p A) :
    K m A B ≤ cap m A B := by
  have he : (↑(m+1:ℕ):ℝ)*p B ≤ 2 := by
    rw [Nat.cast_succ]
    have h₀ := mul_nonneg (p_nonneg A) (sub_nonneg.mpr h.ord)
    exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (m:ℝ)+1)).trans
      (by linarith only [h₀,h.budget,h.upper])
  exact (K_off _ (ih _ hn A B h.ord hp he)).trans (cap_pos _ _ _)

end Domain
end
end BerryUniform

/- Bridge -/

namespace BerryUniform
noncomputable section

lemma V_swap (n : ℕ) (A B : Arm) : V n A B = V n B A :=
  OMA.R_finance_berry_two_armed_bandit_R3.swap_value n A.a A.b B.a B.b

namespace Physical
open BerryTwo

lemma rescale_quad {x y v : ℝ} (S : ℝ) (h : 4*x*(x-y) ≤ v) :
    4*(S*x)*(S*x-S*y) ≤ S^2*v := by
  linear_combination S^2 * h

lemma rescale_survival {X Z y V S r t : ℝ} (hS : 0 < S) (ht : 0 < t)
    (h : X^2 ≤ (S+r)*(Z-X)*(y^2+V)) :
    S/t * (S*X)^2 ≤ (S/t+r/t)*(S*Z-S*X)*((S*y)^2+S^2*V) := by
  field_simp
  exact h

variable (r : ℕ) (A B : Arm) (x z : ℝ)

lemma eqBX (h : 4*x*(x-(mass A*(p (W (D A))-p (W B))+r/(4*mass A+2*r)))
    ≤ r*(mass A*p (W B))/(2*mass A+r/2)) :
    4*x*(x-(1-(dat r A B x z).D+(dat r A B x z).shift)) ≤ (dat r A B x z).vx := by
  rw [eqD,eqShift,eqVX]
  rw [mul_sub (mass A),pXm] at h
  linarith only [h]

lemma eqBZ (h : 4*z*(z-(mass A*(p (W B)-p (W (W A)))+r/(4*mass A+2*r)))
    ≤ r*(mass A*p (W (W A)))/(2*mass A+r/2)) :
    4*z*(z-((dat r A B x z).D-2+(dat r A B x z).shift)) ≤ (dat r A B x z).vz := by
  rw [eqD,eqShift,eqVZ,pZm]
  rw [mul_sub (mass A),pZm] at h
  linarith only [h]

lemma eqBT : 4*(dat r A B x z).T*((dat r A B x z).T-((dat r A B x z).D-2-
    (dat r A B x z).lam)) ≤ (dat r A B x z).vt := by
  rw [eqD,eqLam,eqVT]
  rw [show mass A * p (W B) - A.a - 2 - (mass A * L A - A.a - 2) =
    mass A*(p (W B)-L A) by ring]
  exact rescale_quad (mass A) (quad_tail r (W B) (L A))

lemma eqMean : 1 - (dat r A B x z).d = mass A*(p (W (D A))-p B) := by
  rw [eqd,mul_sub,pXm]
  ring

lemma eqBB : 4*(dat r A B x z).B*((dat r A B x z).B-(1-(dat r A B x z).d))
    ≤ (dat r A B x z).vb := by
  rw [eqMean,eqVB]
  exact rescale_quad (mass A) (J_quad r (W (D A)) B)

lemma eqSurvive : (dat r A B x z).R * (dat r A B x z).B^2 ≤
    ((dat r A B x z).R+(dat r A B x z).a*(dat r A B x z).m) *
    ((dat r A B x z).A-(dat r A B x z).B) * (dat r A B x z).moment := by
  rw [Data.moment,eqMean,eqR,eqM,eqVB]
  have h := survival r (higherXZ A) B
  rw [massX] at h
  exact rescale_survival (mass_pos A) (s_pos A) h
lemma lowerG (U Y : Arm) (w : ℝ) (hw : mass A*(V r Y (W U)-r*p Y)=r*w) :
    mass A*(p Y-p U)-p U*(r*w) ≤ mass A*F r U Y := by
  have hh := free_info r U Y
  rw [V_swap r (W U) Y] at hh
  have hQ : -G r U Y ≤ F r U Y := le_max_left _ _
  rw [← hw]
  have hs := mass_pos A
  linear_combination mass A * hh + mass A * hQ

lemma eqAF (hz : mass A*(V r (W (W A)) (W B)-r*p (W (W A)))=r*z) :
    2-(dat r A B x z).d-(dat r A B x z).m*(dat r A B x z).f*z ≤ (dat r A B x z).A := by
  have h := lowerG r A B (W (W A)) z hz
  rw [F_swap,mul_sub,pZm] at h
  rw [eqd,eqF]
  change 2-(mass A*p B-A.a)-r*p A*(p B/p A)*z ≤ mass A*J r (W (W A)) B
  rw [mul_assoc (r:ℝ),mul_div_cancel₀ _ (p_pos A).ne']
  linarith only [h]

lemma eqU : (p A + r*p A*x)/(1+1/A.a*p A) = mass A*p (D A)-A.a+p (D A)*(r*x) := by
  rw [pD]
  have hs := s_pos A
  have ha := A.ha
  unfold p mass
  field_simp
  ring

lemma eqBF (hx : mass A*(V r (W B) (W (D A))-r*p (W B))=r*x)
    (hg : 0 < G (r+1) (D A) B) (hi : gain r (D A) B) :
    (dat r A B x z).C * ((dat r A B x z).D -
    ((dat r A B x z).p+(dat r A B x z).m*x)/(1+(dat r A B x z).a*(dat r A B x z).p))
      ≤ (dat r A B x z).B := by
  have h := lowerG r A (D A) (W B) x hx
  have hq := (F_cost r (D A) B).trans (gain_cost_pos hi hg)
  rw [eqC,eqD]
  change p B / p (D A) * (mass A*p (W B)-A.a-(p A+r*p A*x)/(1+1/A.a*p A))
    ≤ mass A * J r (W (D A)) B
  rw [eqU,div_mul_eq_mul_div,div_le_iff₀ (p_pos _)]
  have hs := mass_pos A
  have ht := p_pos B
  linear_combination p B * h + mass A * hq

end Physical
end
end BerryUniform

/- Charge -/

namespace BerryUniform
noncomputable section
namespace Physical

lemma charge2 {r : ℕ} {η : ℝ} {A B : Arm} (h : Domain (r+1) η A B)
    (hy : p A ≤ p B) (ha : 1 < A.a) (hg : 0 < G (r+1) (D A) B) (hi : gain r (D A) B) :
    p B * cost r A (W B) ≤ p (W A)*J r (W (W A)) B - p (D A)*J r (W (D A)) B := by
  have hj := h.sep hg
  have hs : mass A ≤ s (W B) := by
    rw [sW]; unfold mass; linarith only [hj]
  have hm := mass_pos A
  obtain ⟨x,hx,hxe,hxv⟩ := adaptive r (W B) (W (D A)) hm hs (massX _).ge
  obtain ⟨z,hz,hze,hzv⟩ := adaptive r (W (W A)) (W B) hm (massZ _).ge hs
  have hb := h.budget
  rw [Nat.cast_succ] at hb
  have hv : BerryTwo.Valid (dat r A B x z) := by
    refine ⟨div_nonneg zero_le_one A.ha.le,(div_le_one A.ha).mpr ha.le,p_nonneg A,h.small,
      ?_,mul_nonneg hm.le (sub_nonneg.mpr hy),mul_nonneg (Nat.cast_nonneg _) (p_nonneg A),
      ?_,?_,?_,hx,hz,mul_nonneg hm.le (J_nonneg _ _ _),mul_nonneg hm.le (cost_nonneg _ _ _),
      eqBX r A B x z hxv,eqBZ r A B x z hzv,eqBT r A B x z,eqBB r A B x z,
      eqBF r A B x z hxe hg hi,eqAF r A B x z hze,?_,eqSurvive r A B x z⟩
    · change p A < p A*(s B-s A)
      exact lt_mul_of_one_lt_right (p_pos A) (by linarith only [hj])
    · change r*p A+p A*(s B-s A)+2*p A ≤ 2
      linarith only [hb,h.upper]
    · rw [eqK]
      change r*p A+2*p A ≤ 1+(B.a-A.a-p A*(s B-s A))
      linarith only [hb,h.success]
    · rw [eqF]
      change p A*(p B/p A) ≤ 1
      rw [mul_div_cancel₀ _ (p_pos A).ne']
      exact (p_lt B).le
    · exact mul_le_mul_of_nonneg_left ((higherXZ A).Jle r B) hm.le
  have hu := BerryTwo.good _ hv
  rw [eqC] at hu
  change p B / p (D A) * (mass A*cost r A (W B)) ≤
    (1+1/A.a)*(mass A*J r (W (W A)) B) - mass A*J r (W (D A)) B at hu
  rw [div_mul_eq_mul_div,div_le_iff₀ (p_pos _)] at hu
  have he : (1+1/A.a)*p (D A)=p (W A) := by
    rw [pD,pW]
    have h₀ := A.ha
    field_simp
  apply le_of_mul_le_mul_left _ hm
  rw [← he]
  linarith only [hu]

end Physical
end
end BerryUniform

/- Base -/

namespace BerryUniform
noncomputable section

def Good (m : ℕ) : Prop :=
  ∀ {η : ℝ} {A B : Arm}, Domain m η A B → K m A B ≤ cap m A B ∧ (p A ≤ p B → gain m A B)

lemma T_zero {A B : Arm} (hy : p A ≤ p B) :
    T 0 A B = p A*(p B-L A)-wt A*(p B-p (D A))+
    (1-p B)*max (p A-p (D B)) 0 := by
  have hF {X Y : Arm} (hle : p X ≤ p Y) : F 0 X Y = p Y-p X := by
    unfold F
    rw [G_zero,neg_sub,max_eq_left (sub_nonneg.mpr hle)]
  have he : F 0 A (D B) = p (D B)-p A+max (p A-p (D B)) 0 := by
    rw [F_J,J,G_zero]
    ring
  unfold T negAvg
  rw [hF (hy.trans (p_ltW B).le),he,hF ((pD_lt A).le.trans hy),F_J 0 (W A) B,G_zero]
  linear_combination p_avg B + T_zero_id A

lemma T_residual {A B : Arm} (ho : s A ≤ s B) (hy : p A ≤ p B) :
    (1-p B)*max (p A-p (D B)) 0 ≤ p A/(s A+1) := by
  have h₀ := p_pos A
  have h₁ := s_pos B
  have h₂ := s_pos A
  have hh : p A-p (D B) ≤ p A/(s B+1) := by
    rw [pD,sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hy h₁.le,ps B]
  refine le_trans (mul_le_of_le_one_left (le_max_right _ _)
    (sub_le_self 1 (p_nonneg B))) ?_
  exact (max_le hh (by positivity)).trans (div_le_div_of_nonneg_left h₀.le
    (by positivity) (add_le_add_left ho 1))

lemma below_win {A B : Arm} (ho : s A ≤ s B) (hp : p A ≤ 2/5) (ha : 1 < A.a)
    (h : p (D B) < p A) : p B ≤ p (W A) := by
  have hs := s_pos A
  have hv := s_pos B
  have h₀ := p_pos A
  have hs' : 5/2 ≤ s A := by
    linarith only [mul_le_mul_of_nonneg_right hp hs.le,ps A,ha]
  have hw : p A/s A ≤ (1-p A)/(s A+1) := by
    rw [div_le_div_iff₀ hs (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hp hs.le,hs',hp]
  rw [pD,div_lt_iff₀ (by positivity)] at h
  have h₁ : p B-p A ≤ p A/s B := by
    rw [le_div_iff₀ hv]
    linarith only [h,ps B]
  have h₂ := h₁.trans ((div_le_div_of_nonneg_left h₀.le hs ho).trans hw)
  rw [pW,le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at h₂
  linarith only [h₂,ps A]

lemma T_base {η : ℝ} {A B : Arm} (h : Domain 0 η A B) (hy : p A ≤ p B) :
    T 0 A B ≤ cap 0 A B := by
  have he := T_residual h.ord hy
  rw [T_zero hy]
  unfold wt cap
  split
  next ha =>
    have hL : p (D A)+2/(s A+1)=L A := by rw [pD,L,← add_div]
    have h₀ := p_pos A
    have hs := s_pos A
    have hh := mul_le_mul_of_nonneg_left hL.le h₀.le
    rw [mul_add,show p A*(2/(s A+1))=2*(p A/(s A+1)) by ring] at hh
    linarith only [hh,he,show 0 ≤ p A/(s A+1) by positivity]
  next ha =>
    rw [zero_mul,sub_zero,cost_zero]
    rcases le_or_gt (p A) (p (D B)) with hl|hl
    · rw [max_eq_right (sub_nonpos.mpr hl),mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (p_nonneg A)
    · have hL : p (W A)+1/(s A+1)=L A := by rw [pW,L,← add_div]; ring
      have hh := mul_le_mul_of_nonneg_left (below_win h.ord h.small (lt_of_not_ge ha) hl) (p_nonneg A)
      have hd : p A*L A = p A*p (W A)+p A/(s A+1) := by
        rw [← hL]; ring
      exact le_trans (by linarith only [hh,hd,he] : _ ≤ (0:ℝ))
        (mul_nonneg (p_nonneg A) (le_max_right _ _))

lemma good_zero {n : ℕ} (ih : Short n) (hn : 1 < n) : Good 0 := by
  intro η A B h
  constructor
  · rcases le_total (p A) (p B) with hy|hy
    · exact K_cap (T_base h hy)
    · exact h.easy ih hn hy
  · intro hy
    apply gain_weak
    rw [G_zero]
    exact sub_nonpos.mpr ((pD_lt A).le.trans hy)
end
end BerryUniform

/- Step -/

namespace BerryUniform
noncomputable section

lemma prev_gain {m : ℕ} (ih : Good m) {η : ℝ} {A B : Arm} (h : Domain (m+1) η A B)
    (hy : p A ≤ p B) : gain m (D A) B := by
  rcases le_or_gt (s (D A)) (s B) with ho|ho
  · exact (ih (h.left_fail ho)).2 ((pD_lt A).le.trans hy)
  · apply gain_weak
    have hc := h.success
    rw [sD] at ho
    unfold s at ho
    apply G_bad
    · change A.a ≤ B.a
      linarith only [hc,h.pos]
    · change B.b ≤ A.b+1+1
      linarith only [hc,ho,h.pos]

lemma Kavg_cap {m : ℕ} (ih : Good m) {η : ℝ} {A B : Arm} (h : Domain (m+1) η A B) :
    Kavg m A B ≤ cap (m+1) A B := by
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih h.win).1 (p_nonneg B))
    (mul_le_mul_of_nonneg_left (ih h.fail).1 (q_nonneg B))) ?_
  unfold cap
  split
  · simp
  · rw [cost_succ]
    exact le_of_eq (by ring)

lemma Kavg_one {m : ℕ} (ih : Good m) {η : ℝ} {A B : Arm} (h : Domain (m+1) η A B)
    (ha : 1 < A.a) (hg : 0 < G (m+1) (D A) B) :
    Kavg m A B ≤ p B * (p A * cost m A (W B)) := by
  have hw := (ih h.win).1
  rw [cap,if_neg ha.not_ge] at hw
  have hd := K_off m (hg.le.trans (G_fail (m+1) A B))
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hw (p_nonneg B))
    (mul_le_mul_of_nonneg_left hd (q_nonneg B))) (by rw [mul_zero,add_zero])

lemma terminal {m : ℕ} (ih : Good m) {η : ℝ} {A B : Arm} (h : Domain (m+1) η A B)
    (hy : p A ≤ p B) (ha : 1 < A.a) (hg : 0 < G (m+1) (D A) B) :
    T (m+1) A B ≤ 0 := by
  have hi := prev_gain ih h hy
  have hh := mul_le_mul_of_nonneg_left (Physical.charge2 h hy ha hg hi) (p_nonneg A)
  have he : p (D A)-p A*(1-p (W A)) = p A*p (D A) := by
    linarith only [p_avg A]
  rw [T_step,wt,if_neg ha.not_ge,add_zero,one_mul,one_mul,he]
  unfold gain at hi
  linarith only [hi,hh,Kavg_one ih h ha hg]

lemma T_bound {m : ℕ} (ih : Good m) {η : ℝ} {A B : Arm} (h : Domain (m+1) η A B)
    (hy : p A ≤ p B) : T (m+1) A B ≤ cap (m+1) A B := by
  have he := mul_nonpos_of_nonpos_of_nonneg (coeff A) (J_nonneg m (W (W A)) B)
  linarith only [T_le (prev_gain ih h hy),he,Kavg_cap ih h]

theorem good_below {n : ℕ} (sh : Short n) (m : ℕ) (hn : m+1 < n) : Good m := by
  induction m with
  | zero => exact good_zero sh hn
  | succ m ih =>
    have ih' : Good m := ih (by omega)
    intro η A B h
    constructor
    · rcases le_total (p A) (p B) with hy|hy
      · exact K_cap (T_bound ih' h hy)
      · exact h.easy sh hn hy
    · intro hy
      rcases le_or_gt (G (m+1) (D A) B) 0 with hg|hg
      · exact gain_weak hg
      · apply gain_T hg
        rcases le_or_gt A.a 1 with ha|ha
        · have hh := T_bound ih' h hy
          rwa [cap,if_pos ha] at hh
        · exact terminal ih' h hy ha hg

lemma below_cost {n m : ℕ} (sh : Short n) (hn : m+1 < n)
    {η : ℝ} {A B : Arm} (h : Domain m η A B) (hy : p A ≤ p B)
    (hg : 0 < G m (D A) B) : negAvg m A B ≤ p A * J m (W A) B :=
  gain_cost ((good_below sh m hn h).2 hy) hg

end
end BerryUniform

/- Track -/

namespace BerryUniform
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
noncomputable section

/- A and C have received the same observations. C and Y descend from the
   reference arm R. The success margins count at least one observation. -/
structure Track (R A C : Arm) : Prop where
  ord : s A ≤ s C
  same : C.a = A.a + p R * (s C - s A)
  above : p R ≤ p C
  length : s R+1 ≤ s C
  success : R.a+1 ≤ C.a

structure Played (R Y : Arm) : Prop where
  length : s R+1 ≤ s Y
  success : R.a+1 ≤ Y.a

def Room (m : ℕ) (R C Y : Arm) : Prop :=
  p R * ((s C-s R)+(s Y-s R)+(m:ℝ)) ≤ 2

variable {m n : ℕ} {R A C Y : Arm}

lemma Track.mean (h : Track R A C) : p C ≤ p A := by
  rw [show p A = A.a/s A by rfl,le_div_iff₀ (s_pos A)]
  have he := mul_le_mul_of_nonneg_right h.above (sub_nonneg.mpr h.ord)
  linarith only [he,h.same,ps C]

lemma first_track (ho : s A ≤ s R) (he : p A = p R) : Track R (W A) (W R) := by
  have hh : p R*s A=A.a := by rw [← he,ps]
  refine ⟨?_,?_,(p_ltW R).le,(sW R).ge,le_rfl⟩
  · rw [sW,sW]; linarith only [ho]
  · rw [sW,sW]
    change R.a+1=A.a+1+_
    linarith only [hh,ps R]

lemma Track.win (h : Track R A C) : Track R (W A) (W C) := by
  refine ⟨?_,?_,h.above.trans (p_ltW C).le,?_,h.success.trans (le_add_of_nonneg_right zero_le_one)⟩
  · rw [sW,sW]; linarith only [h.ord]
  · rw [sW,sW]
    change C.a+1=A.a+1+_
    linarith only [h.same]
  · rw [sW]; linarith only [h.length]

lemma Track.fail (h : Track R A C) (hp : p R ≤ p (D C)) : Track R (D A) (D C) := by
  refine ⟨?_,?_,hp,?_,h.success⟩
  · rw [sD,sD]; linarith only [h.ord]
  · rw [sD,sD,add_sub_add_right_eq_sub]; exact h.same
  · rw [sD]; linarith only [h.length]

lemma Played.win (h : Played R Y) : Played R (W Y) := by
  refine ⟨?_,h.success.trans (le_add_of_nonneg_right zero_le_one)⟩
  rw [sW]; linarith only [h.length]

lemma Played.fail (h : Played R Y) : Played R (D Y) := by
  refine ⟨?_,h.success⟩
  rw [sD]; linarith only [h.length]

lemma Room.aw (h : Room (m+1) R C Y) : Room m R (W C) Y := by
  unfold Room at h ⊢
  rw [Nat.cast_succ] at h
  rw [sW]
  linarith only [h]

lemma Room.af (h : Room (m+1) R C Y) : Room m R (D C) Y := by
  unfold Room at h ⊢
  rw [Nat.cast_succ] at h
  rw [sD]
  linarith only [h]

lemma Room.bw (h : Room (m+1) R C Y) : Room m R C (W Y) := by
  unfold Room at h ⊢
  rw [Nat.cast_succ] at h
  rw [sW]
  linarith only [h]

lemma Room.bf (h : Room (m+1) R C Y) : Room m R C (D Y) := by
  unfold Room at h ⊢
  rw [Nat.cast_succ] at h
  rw [sD]
  linarith only [h]

lemma Track.cross (h : Track R A C) (sh : Short n) (hn : m < n)
    (hr : Room m R (D C) Y) (hy : Y=R ∨ Played R Y) (hp : p (D C) < p R) :
    J m (D C) Y = 0 := by
  have hy₀ : s R ≤ s Y := by
    rcases hy with he|he
    · exact le_of_eq (congrArg s he.symm)
    · linarith only [he.length]
  have h₀ : 1 < p R*(s (D C)-s R) := by
    have hh := mul_lt_mul_of_pos_right hp (s_pos (D C))
    rw [ps] at hh
    change C.a < _ at hh
    linarith only [hh,h.success,ps R]
  unfold Room at hr
  have hm := mul_nonneg (p_nonneg R) (Nat.cast_nonneg (α:=ℝ) m)
  have h₁ : p R*(s Y-s R) < 1 := by linarith only [hr,hm,h₀]
  have ho : s Y ≤ s (D C) := by
    apply le_of_mul_le_mul_left _ (p_pos R)
    linarith only [h₁,h₀]
  have hu : p R ≤ p Y := by
    rcases hy with he|he
    · rw [he]
    · rw [show p Y = Y.a/s Y by rfl,le_div_iff₀ (s_pos _)]
      linarith only [he.success,h₁,ps R]
  have hb : (m:ℝ)*p (D C) ≤ 2 := by
    have he := mul_nonneg (p_nonneg R) (sub_nonneg.mpr hy₀)
    linarith only [hr,h₀,he,mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg (α:=ℝ) m)]
  apply max_eq_right
  rw [G_swap]
  exact neg_nonpos.mpr (sh _ hn Y _ ho (hp.le.trans hu) hb)

lemma Track.gap (h : Track R A C) (sh : Short n) (hn : m < n)
    (hr : Room m R C Y) (hy : Played R Y) : G m C Y ≤ G m A Y := by
  induction m generalizing A C Y with
  | zero =>
    rw [G_zero,G_zero]
    exact sub_le_sub h.mean le_rfl
  | succ m ih =>
    have hn' : m < n := by omega
    have hw : J m (W C) Y ≤ J m (W A) Y :=
      max_le_max_right _ (ih h.win hn' hr.aw hy)
    have hd : J m (D C) Y ≤ J m (D A) Y := by
      rcases le_or_gt (p R) (p (D C)) with hp|hp
      · exact max_le_max_right _ (ih (h.fail hp) hn' hr.af hy)
      · rw [h.cross sh hn' hr.af (.inr hy) hp]
        exact J_nonneg _ _ _
    rw [G_succ,G_succ]
    apply sub_le_sub
    · exact avg_le (p_nonneg C) (p_lt C).le h.mean hw hd (J_order m A Y)
    · exact add_le_add
        (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg (ih h hn' hr.bw hy.win)))
          (p_nonneg Y))
        (mul_le_mul_of_nonneg_left (max_le_max_right _ (neg_le_neg (ih h hn' hr.bf hy.fail)))
          (q_nonneg Y))

end
end BerryUniform

/- Untouched -/

namespace BerryUniform
open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
noncomputable section
variable {m n : ℕ} {R A C Y : Arm}

lemma Track.domain (h : Track R A C) (hr : Room (m+1) R C R) (hp : p R ≤ 2/5)
    (ho : s R < s A) : Domain m (min 1 (A.a-R.a)) R A := by
  have he : R.a < A.a := by
    have hh := mul_le_mul_of_nonneg_right (h.above.trans h.mean) (s_pos A).le
    linarith only [hh,ps A,ps R,mul_lt_mul_of_pos_left ho (p_pos R)]
  refine ⟨ho.le,hp,lt_min one_pos (sub_pos.mpr he),min_le_left _ _,?_,?_⟩
  · linarith only [min_le_right (1:ℝ) (A.a-R.a)]
  · unfold Room at hr
    rw [Nat.cast_succ] at hr
    rw [← sub_le_iff_le_add']
    apply le_min
    · linarith only [hr,mul_nonneg (p_nonneg R) (sub_nonneg.mpr h.ord)]
    · linarith only [hr,h.success,h.same]

lemma Track.nocost (h : Track R A C) (sh : Short n) (hn : m+1 < n) (hr : Room (m+1) R C R)
    (hp : p R ≤ 2/5) (hg : 0 < posAvg m A R - p R * F m A (W R)) : F m A (D R) = 0 := by
  rcases le_or_gt (s A) (s R) with ho|ho
  · apply F_eq
    have hh : s A ≤ s (D R) := by rw [sD]; linarith only [ho]
    refine sh m (by omega) A _ hh ((pD_lt R).le.trans (h.above.trans h.mean)) ?_
    unfold Room at hr
    rw [Nat.cast_succ] at hr
    have h₁ := mul_le_mul_of_nonneg_left (pD_lt R).le (Nat.cast_nonneg (α:=ℝ) m)
    have h₂ := mul_le_mul_of_nonneg_left h.length (p_nonneg R)
    linarith only [hr,h₁,h₂,p_pos R]
  · have hh : G m (D R) A ≤ 0 := by
      by_contra! hpos
      have hh := below_cost sh hn (h.domain hr hp ho) (h.above.trans h.mean) hpos
      unfold negAvg at hh
      rw [F_swap,F_swap] at hh
      unfold posAvg at hg
      rw [F_swap] at hg
      exact hg.not_ge (sub_nonpos.mpr hh)
    rw [F_swap]
    exact max_eq_right hh

lemma Track.untouched (h : Track R A C) (sh : Short n) (hn : m < n)
    (hr : Room m R C R) (hp : p R ≤ 2/5) : J m C R ≤ J m A R := by
  induction m generalizing A C with
  | zero =>
    apply max_le_max_right
    rw [G_zero,G_zero]
    exact sub_le_sub h.mean le_rfl
  | succ m ih =>
    have hn' : m < n := by omega
    have hw : J m (W C) R ≤ J m (W A) R := ih h.win hn' hr.aw
    have hd : J m (D C) R ≤ J m (D A) R := by
      rcases le_or_gt (p R) (p (D C)) with hq|hq
      · exact ih (h.fail hq) hn' hr.af
      · rw [h.cross sh hn' hr.af (.inl rfl) hq]
        exact J_nonneg _ _ _
    have h₁ : posAvg m C R ≤ posAvg m A R :=
      avg_le (p_nonneg C) (p_lt C).le h.mean hw hd (J_order m A R)
    have h₂ : F m A (W R) ≤ F m C (W R) :=
      max_le_max_right _ (neg_le_neg (h.gap sh hn' hr.bw ⟨(sW R).ge,le_rfl⟩))
    have h₃ : G (m+1) C R ≤ posAvg m A R - p R * F m A (W R) := by
      rw [G_succ]
      exact sub_le_sub h₁ ((mul_le_mul_of_nonneg_left h₂ (p_nonneg R)).trans (F_cost _ _ _))
    refine max_le ?_ (J_nonneg _ _ _)
    rcases le_or_gt (G (m+1) C R) 0 with hz|hz
    · exact hz.trans (J_nonneg _ _ _)
    · refine h₃.trans (le_trans ?_ (show G (m+1) A R ≤ J (m+1) A R from le_max_left _ _))
      rw [G_succ,negAvg,h.nocost sh hn hr hp (hz.trans_le h₃),mul_zero,add_zero]

end
end BerryUniform

/- Matched -/

namespace BerryUniform
noncomputable section
variable {m n : ℕ} {R A Y : Arm}

lemma loss_mono (sh : Short n) (hn : m < n) (ho : s A ≤ s R) (he : p A = p R)
    (hp : p R ≤ 2/5) (hy : Played R Y) (hr : Room m R R Y) :
    F m A Y ≤ F m R Y := by
  induction m generalizing Y with
  | zero =>
    unfold F
    rw [G_zero,G_zero,he]
  | succ m ih =>
    have hv : s R ≤ s Y := by linarith only [hy.length]
    have hn' : m < n := by omega
    rcases le_or_gt (p R) (p Y) with hμ|hμ
    · have hh : Domain m 1 R Y := by
        refine ⟨hv,hp,one_pos,le_rfl,hy.success,?_⟩
        unfold Room at hr
        rw [Nat.cast_succ] at hr
        linarith only [hr]
      have h₁ : negAvg m A Y ≤ negAvg m R Y :=
        add_le_add (mul_le_mul_of_nonneg_left (ih hn' hy.win hr.bw) (p_nonneg Y))
          (mul_le_mul_of_nonneg_left (ih hn' hy.fail hr.bf) (q_nonneg Y))
      have h₂ : p R * J m (W R) Y ≤ p A * J m (W A) Y := by
        rw [he]
        exact mul_le_mul_of_nonneg_left (max_le_max_right _
          ((first_track ho he).gap sh hn' hr.aw hy)) (p_nonneg R)
      have h₃ : -G (m+1) A Y ≤ negAvg m R Y - p R * J m (W R) Y := by
        rw [G_succ]
        unfold posAvg
        linarith only [h₁,h₂,mul_nonneg (q_nonneg A) (J_nonneg m (D A) Y)]
      refine max_le (h₃.trans ?_) (F_nonneg _ _ _)
      rcases le_or_gt (G m (D R) Y) 0 with hg|hg
      · refine le_trans ?_ (show -G (m+1) R Y ≤ F (m+1) R Y from le_max_left _ _)
        rw [G_succ]
        unfold posAvg
        rw [show J m (D R) Y = 0 from max_eq_right hg]
        exact le_of_eq (by ring)
      · exact le_trans (sub_nonpos.mpr (below_cost sh hn hh hμ hg)) (F_nonneg _ _ _)
    · have hb : (↑(m+1:ℕ):ℝ)*p Y ≤ 2 := by
        unfold Room at hr
        have h₀ := mul_nonneg (p_nonneg R) (sub_nonneg.mpr hv)
        have h₁ := mul_le_mul_of_nonneg_left hμ.le (Nat.cast_nonneg (α:=ℝ) (m+1))
        linarith only [hr,h₀,h₁]
      rw [F_eq _ (sh _ hn A Y (ho.trans hv) (hμ.le.trans_eq he.symm) hb)]
      exact F_nonneg _ _ _

lemma diagonal (sh : Short (m+1)) (ho : s A ≤ s R) (he : p A = p R)
    (hp : p R ≤ 2/5) (hb : (↑(m+1:ℕ):ℝ)*p R ≤ 2) : 0 ≤ G (m+1) A R := by
  have hr : Room (m+1) R R R := by
    unfold Room
    rw [sub_self,add_zero,zero_add,mul_comm]
    exact hb
  have hn := Nat.lt_succ_self m
  have h₁ := (first_track ho he).untouched sh hn hr.aw hp
  have h₂ := loss_mono sh hn ho he hp ⟨(sW R).ge,le_rfl⟩ hr.bw
  have hf : 0 ≤ G m A (D R) := by
    have h₀ : s A ≤ s (D R) := by rw [sD]; linarith only [ho]
    refine sh m hn A _ h₀ ((pD_lt R).le.trans_eq he.symm) ?_
    rw [Nat.cast_succ] at hb
    exact (mul_le_mul_of_nonneg_left (pD_lt R).le (Nat.cast_nonneg m)).trans
      (by linarith only [hb,p_pos R])
  rw [F_swap m R (W R)] at h₂
  rw [G_succ]
  unfold posAvg negAvg
  rw [F_eq m hf,he]
  linarith only [mul_le_mul_of_nonneg_left (h₂.trans h₁) (p_nonneg R),
    mul_nonneg (q_nonneg R) (J_nonneg m (D A) R)]

end
end BerryUniform

/- Final -/

namespace BerryUniform
open OMA.S_finance_berry_two_armed_bandit

def InitialCases : Prop :=
  ∀ (n : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a+b ≤ c+d → c/(c+d) ≤ a/(a+b) → a+b+n ≤ c+d+4 →
    pullSecond n a b c d ≤ pullFirst n a b c d

lemma two_gap (small : InitialCases) (n : ℕ) (A B : Arm) (ho : s A ≤ s B)
    (he : p B ≤ p A) (hb : (n:ℝ)*p B ≤ 2) : 0 ≤ G n A B := by
  induction n using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    rcases le_or_gt n 4 with hn|hn
    · have h₀ : (n:ℝ) ≤ 4 := by exact_mod_cast hn
      exact sub_nonneg.mpr (small n A.a A.b B.a B.b A.ha A.hb B.ha B.hb ho he
        (show s A + (n:ℝ) ≤ s B + 4 by linarith only [ho,h₀]))
    · have h₀ : (5:ℝ) ≤ n := by exact_mod_cast hn
      have hp : p B ≤ 2/5 := by
        linarith only [mul_le_mul_of_nonneg_right h₀ (p_nonneg B),hb]
      have sh : Short n := ih
      obtain ⟨C,hs,hy,ha,hb'⟩ := lower_arm he
      refine le_trans ?_ (G_mono n B ha hb')
      cases n with
      | zero => omega
      | succ m => exact diagonal sh (hs.le.trans ho) hy hp hb

theorem uniform_of_initial (small : InitialCases) (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ho : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b)) (hr : (n:ℝ)*(c/(c+d)) ≤ 2) :
    pullSecond n a b c d ≤ pullFirst n a b c d :=
  sub_nonneg.mp (two_gap small n ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩ ho he hr)

end BerryUniform

namespace BerryUniform
open OMA.S_finance_berry_two_armed_bandit

/-- Two expected further successes suffice, including the boundary. -/
theorem uniform_two (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ho : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b)) (hr : (n:ℝ)*(c/(c+d)) ≤ 2) :
    pullSecond n a b c d ≤ pullFirst n a b c d :=
  uniform_of_initial OMA.R_finance_berry_two_armed_bandit_R3.finite_range n a b c d
    ha hb hc hd ho he hr

end BerryUniform
