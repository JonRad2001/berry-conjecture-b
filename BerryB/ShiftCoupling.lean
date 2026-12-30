import BerryB.ShiftHistory

/-!
One induction on positive parts compares both assignments of all
records. One record may be empty. Only its common expected amount is
charged, so a first failure on a fresh arm uses the one-arm reserve.
-/
namespace BerryUniform.Shift
noncomputable section

open OMA.R_finance_berry_two_armed_bandit_R3 (avg_le)
open BerryUniform.Minimum (shared shared_symm shared_eq)

variable {X Y A B C Z : Arm} {i j k l n h : ℕ}

lemma Pair.at_zero (a : Pair X Y A C 0 0) : A = X ∧ C = Y := by
  have eq (U V : Arm) (hu : U.a = V.a+ (0:ℕ)) (hs : s U = s V+(0:ℕ)) : U = V := by
    simp only [Nat.cast_zero,add_zero] at hu hs
    exact Minimum.same (by rw [p,p,hu,hs]) hs
  exact ⟨eq A X a.left a.ms,eq C Y a.right a.mt⟩

def Fresh (n : ℕ) (X Y : Arm) : Prop :=
  ∀ {A C : Arm} {i k h : ℕ}, Pair X Y A C i k → 0 < k → k ≤ i → p Y*i ≤ k →
    h+1+i ≤ n → shared h Y A ≤ p Y * J h (W Y) A

/-- All records on the first side have at least one success. On
the second side the empty record is allowed. -/
def Compare (n h : ℕ) (X Y : Arm) : Prop :=
  ∀ {A C B Z : Arm} {i k j l : ℕ}, Pair X Y A C i k → Pair X Y B Z j l →
    0 < k → k ≤ i → l ≤ j → p Y*i ≤ k → p Y*j ≤ l → h+i+j ≤ n →
    J h C B ≤ J h A Z

lemma average (o : Base X Y) (exit : Drop n X Y) (ih : Compare n h X Y)
    (a : Pair X Y A C i k) (b : Pair X Y B Z j l)
    (hk : 0 < k) (hi : k ≤ i) (hl : l ≤ j)
    (u : p Y*i ≤ k) (v : p Y*j ≤ l) (time : h+1+i+j ≤ n) :
    posAvg h C B ≤ posAvg h A Z := by
  refine avg_le (p_nonneg _) (p_lt _).le (a.order o u) ?_ ?_ (J_order _ _ _)
  · exact ih a.win b (by omega) (by omega) hl
      (by push_cast;linarith only [u,p_lt Y]) v (by omega)
  rcases le_or_gt (p Y*(i+1)) k with kept|gone
  · exact ih a.fail b hk (by omega) hl (by simpa using kept) v (by omega)
  exact exit a b hk hi hl u gone v time

lemma compare (o : Base X Y) (exit : Drop n X Y) (pay : Fresh n X Y)
    (h : ℕ) : Compare n h X Y := by
  induction h with
  | zero =>
    intro A C B Z i k j l a b _ _ _ u v _
    rw [J,J,G_zero,G_zero]
    exact max_le_max_right _ (sub_le_sub (a.order o u) (b.order o v))
  | succ h ih =>
    intro A C B Z i k j l a b hk hi hl u v time
    have left := average o exit ih a b hk hi hl u v time
    have right : shared h Z A ≤ posAvg h B C := by
      rcases Nat.eq_zero_or_pos l with h₀|h₀
      · have ej : j = 0 := by
          by_contra! h'
          have hp := mul_pos (p_pos Y) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h'))
          rw [h₀,Nat.cast_zero] at v
          exact hp.not_ge v
        subst l j
        obtain ⟨hb,hz⟩ := b.at_zero
        subst B Z
        have fresh := pay a hk hi u (by omega)
        have win := ih (Pair.first X Y) a (by omega) le_rfl hi
          (by simpa using (p_lt Y).le) u (by omega)
        rw [posAvg,o.same]
        exact fresh.trans ((mul_le_mul_of_nonneg_left win (p_nonneg Y)).trans
          (le_add_of_nonneg_right (mul_nonneg (q_nonneg Y) (J_nonneg _ _ _))))
      exact (min_le_left _ _).trans (average o exit ih b a h₀ hl hi v u (by omega))
    rw [shared_eq,pos_flip] at right
    rw [J,G_succ,pos_flip]
    refine max_le ?_ (J_nonneg _ _ _)
    rw [F_swap] at right
    -- Use the positive part of the target as the exact remaining allowance.
    linarith only [left,right]

lemma fresh (o : Base X Y) (ih : Earlier n)
    (bud : Budget (p Y) (n+s X-s Y)) : Fresh n X Y := by
  intro A C i k h a _ _ good time
  have t : (h:ℝ)+1+i ≤ n := by exact_mod_cast time
  have cmp := a.above o good
  rcases le_or_gt (G h (D Y) A) 0 with g|g
  · exact (min_le_left _ _).trans (by rw [posAvg,show J h (D Y) A = 0 from
      max_eq_right g,mul_zero,add_zero])
  have mass : s (D Y) < s A := by
    by_contra! hh
    have low : 0 ≤ G h A (D Y) := ih h (by omega) A (D Y) hh
      ((pD_lt Y).le.trans cmp) (bud.mono (pD_lt Y).le (by
        rw [sD,a.ms];linarith only [t]))
    rw [G_swap] at g
    exact g.not_ge (neg_nonpos.mpr low)
  have hy : Y.a ≤ A.a := Minimum.shape_le cmp (by rw [sD] at mass; linarith)
  have paid := reserve ih (m:=h) (by omega) hy (bud.mono le_rfl (by rw [a.ms];linarith only [t]))
  exact (min_le_right _ _).trans (gain_cost paid.gain' g)

lemma base_case (o : Base X Y) (exit : Drop n X Y) (pay : Fresh n X Y)
    (hz : ∀ h : ℕ, h+1 = n → 0 ≤ G h X (D Y)) : 0 ≤ G n X Y := by
  cases n with
  | zero => rw [G_zero,o.same,sub_self]
  | succ h =>
    have step := compare o exit pay h (Pair.first X Y) (Pair.empty X Y)
      (by omega) le_rfl le_rfl (by simpa using (p_lt Y).le) (by simp) (by omega)
    rw [G_succ,sub_nonneg,posAvg,negAvg,F_eq _ (hz h rfl),F_swap,o.same,mul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left step (p_nonneg Y)).trans
      (le_add_of_nonneg_right (mul_nonneg (q_nonneg Y) (J_nonneg _ _ _)))

theorem shifted (n : ℕ) : Case n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X Y ho hp hb
    obtain ⟨U,hu,hp',ha,hb'⟩ := lower_arm hp
    have o : Base U Y := ⟨hu.le.trans ho,hp'⟩
    have bud : Budget (p Y) (n+s U-s Y) := by rw [hu];exact hb
    refine le_trans (base_case o (dropped o bud) (fresh o ih bud) ?_) (G_mono n Y ha hb')
    intro h eh
    apply ih h (by omega) U (D Y) (by rw [sD]; linarith only [o.order])
      ((pD_lt Y).le.trans_eq hp'.symm)
    apply bud.mono (pD_lt Y).le
    rw [← eh,sD]
    push_cast
    linarith

theorem extended {n : ℕ} (X Y : Arm) (ho : s X ≤ s Y) (hp : p Y ≤ p X)
    (bound : n+s X-s Y ≤ 2*(⌊1/p Y⌋₊:ℝ)+5) : 0 ≤ G n X Y :=
  shifted n X Y ho hp ((budget_floor (p_pos Y)).mpr bound)

end
end BerryUniform.Shift
