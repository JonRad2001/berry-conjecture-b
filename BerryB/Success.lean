import BerryB.Integral
import BerryB.Quantitative

/-!
For a fixed comparison arm C, a single inequality after a success suffices.
Only rival posteriors with nonnegative integer records are used. The
first arm A can have any strictly smaller positive concentration.
-/

namespace BerryUniform.Integral

open OMA.S_finance_berry_two_armed_bandit

noncomputable section

/-- Two posteriors of the same prior, with the first arm fresh. -/
structure Record (C Y : Arm) : Prop where
  good : p C ≤ p Y
  wins : ∃ k : ℕ, Y.a = C.a + k
  losses : ∃ k : ℕ, Y.b = C.b + k

variable {A C X Y : Arm} {n : ℕ}

lemma Record.self (C : Arm) : Record C C := ⟨le_rfl,⟨0,by simp⟩,⟨0,by simp⟩⟩

lemma Record.int (r : Record C Y) : ∃ k : ℤ, C.a - Y.a = k := by
  obtain ⟨i,hi⟩ := r.wins
  refine ⟨-(i : ℤ),?_⟩
  push_cast
  linarith only [hi]

lemma Record.failures (r : Record C Y) : C.b ≤ Y.b := by
  obtain ⟨i,hi⟩ := r.losses
  rw [hi]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma Record.mass (r : Record C Y) : s C ≤ s Y := by
  obtain ⟨i,hi⟩ := r.wins
  unfold s
  rw [hi]
  exact add_le_add (le_add_of_nonneg_right (Nat.cast_nonneg i)) r.failures

lemma Record.win (r : Record C Y) : Record C (W Y) := by
  obtain ⟨i,hi⟩ := r.wins
  refine ⟨r.good.trans (p_ltW Y).le,⟨i+1,?_⟩,r.losses⟩
  change Y.a+1 = _
  rw [hi,Nat.cast_succ,add_assoc]

lemma Record.fail (r : Record C Y) (h : p C ≤ p (D Y)) : Record C (D Y) := by
  obtain ⟨i,hi⟩ := r.losses
  refine ⟨h,r.wins,⟨i+1,?_⟩⟩
  change Y.b+1 = _
  rw [hi,Nat.cast_succ,add_assoc]

/-- A rival with no failures either has the initial prior or already
dominates the success child. The latter case has nothing to pay. -/
lemma Record.live (r : Record C Y) (h : 0 < G n (W C) Y) :
    Y = C ∨ (C.a+1 ≤ Y.a ∧ C.b+1 ≤ Y.b) := by
  obtain ⟨i,hi⟩ := r.wins
  obtain ⟨j,hj⟩ := r.losses
  cases i with
  | zero =>
    have he : Y.a = C.a := by simpa using hi
    have hh : s C = s Y := by
      apply le_antisymm r.mass
      by_contra! h'
      have hlt : p Y < p C := by
        unfold p
        rw [he]
        exact div_lt_div_of_pos_left C.ha (s_pos C) h'
      exact hlt.not_ge r.good
    have hp : p Y = p C := by unfold p; rw [he,hh]
    exact .inl (Minimum.same hp hh.symm)
  | succ i =>
    have hw : C.a+1 ≤ Y.a := by
      rw [hi,Nat.cast_succ]; linarith only [Nat.cast_nonneg (α:=ℝ) i]
    cases j with
    | zero =>
      have he : Y.b = C.b := by simpa using hj
      exact False.elim (h.not_ge (G_bad n hw he.le))
    | succ j =>
      exact .inr ⟨hw, by rw [hj,Nat.cast_succ]; linarith only [Nat.cast_nonneg (α:=ℝ) j]⟩

/-- Difference between the positive parts after the two observations. -/
def spread (m : ℕ) (C Y : Arm) : ℝ := J m (W C) Y - J m (D C) Y

/-- The expected cost that the first arm has to cover is bounded by the
success probability times the difference, at every horizon. -/
theorem shared_le (n : ℕ) (r : Record C Y) :
    Minimum.shared n C Y ≤ p C * spread n C Y := by
  have hd : J n (D C) Y ≤ J (n+1) C Y :=
    max_le_max_right _ (descent n r.int r.failures).le
  rw [Minimum.shared_eq,F_J,G_succ,posAvg,spread]
  linarith only [hd]

lemma shared_inactive (h : 0 ≤ G n C (W Y)) : Minimum.shared n C Y ≤ 0 := by
  have hd : 0 ≤ G n C (D Y) := h.trans
    (G_anti n C (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one))
  exact le_trans (min_le_right _ _) (by
    rw [negAvg,F_eq n h,F_eq n hd,mul_zero,mul_zero,add_zero])

def Compare (n : ℕ) : Prop :=
  ∀ A C Y : Arm, p A = p C → s A ≤ s C → Record C Y → F n A Y ≤ F n C Y

lemma ordered (h : Compare n) (ho : s A ≤ s Y) (he : p Y ≤ p A) : 0 ≤ G n A Y := by
  obtain ⟨X,hs,hp,ha,hb⟩ := lower_arm he
  have t := h X Y Y hp (hs.le.trans ho) (Record.self Y)
  have hs' : G n Y Y = 0 := by linarith only [G_swap n Y Y]
  rw [F_eq n hs'.ge,F] at t
  exact (neg_nonpos.mp ((le_max_left _ _).trans t)).trans (G_mono n Y ha hb)

/-- A sufficient success comparison. The hypotheses only concern A,C,Y
and the two success children of the reference pair at the same horizon.
No comparison of A versus Y at the next horizon is assumed. -/
def OneWin : Prop :=
  ∀ (m : ℕ) (A C Y : Arm), p A = p C → s A < s C → Record C Y →
    (Y = C ∨ (C.a+1 ≤ Y.a ∧ C.b+1 ≤ Y.b)) →
    2 < p C * (s Y - s C + ((m:ℝ)+1)) →
    G m C (W Y) < 0 → 0 < G m (W C) Y →
    spread m C Y ≤ J m (W A) Y

lemma neg_le (h : Compare n) (he : p A = p C) (ho : s A ≤ s C) (r : Record C Y) :
    negAvg n A Y ≤ negAvg n C Y := by
  have hw := h A C (W Y) he ho r.win
  have hd : F n A (D Y) ≤ F n C (D Y) := by
    rcases le_or_gt (p C) (p (D Y)) with hd|hd
    · exact h A C (D Y) he ho (r.fail hd)
    · have h₁ : s A ≤ s (D Y) := by rw [sD]; linarith only [ho,r.mass]
      rw [F_eq _ (ordered h h₁ (hd.le.trans_eq he.symm))]
      exact F_nonneg _ _ _
  exact add_le_add (mul_le_mul_of_nonneg_left hw (p_nonneg Y))
    (mul_le_mul_of_nonneg_left hd (q_nonneg Y))

lemma payment (h : Compare n) (he : p A = p C) (ho : s A ≤ s C) (r : Record C Y)
    (hh : F (n+1) C Y < F (n+1) A Y) :
    posAvg n A Y < Minimum.shared n C Y := by
  have hp := (F_nonneg (n+1) C Y).trans_lt hh
  have hn : G (n+1) A Y < 0 := by
    by_contra! h'
    rw [F_eq _ h'] at hp
    exact lt_irrefl _ hp
  have hw : F (n+1) A Y = negAvg n A Y - posAvg n A Y := by
    rw [F,max_eq_left (neg_nonneg.mpr hn.le),G_succ,neg_sub]
  rw [Minimum.shared_eq]
  linarith only [hh,hw,neg_le h he ho r]

lemma step (h : Compare n) (test : OneWin) : Compare (n+1) := by
  intro A C Y he ho r
  rcases ho.eq_or_lt with hsame|hs
  · rw [Minimum.same he hsame]
  by_contra! hh
  have hp := payment h he ho r hh
  have hz : p C * J n (W A) Y ≤ posAvg n A Y := by
    rw [← he,posAvg]
    exact le_add_of_nonneg_right (mul_nonneg (q_nonneg A) (J_nonneg _ _ _))
  have hm := (mul_nonneg (p_nonneg C) (J_nonneg n (W A) Y)).trans hz
  have hy : G n C (W Y) < 0 := by
    by_contra! h'
    exact hp.not_ge ((shared_inactive h').trans hm)
  have hw : J n (W A) Y < spread n C Y :=
    lt_of_mul_lt_mul_left ((hz.trans_lt hp).trans_le (shared_le n r)) (p_nonneg C)
  have hw' : 0 < G n (W C) Y := by
    by_contra! h'
    have hzero : J n (W C) Y = 0 := max_eq_right h'
    rw [spread,hzero] at hw
    linarith only [hw,J_nonneg n (D C) Y,J_nonneg n (W A) Y]
  have live := r.live hw'
  have high : 2 < p C * (s Y - s C + ((n:ℝ)+1)) := by
    by_contra! low
    apply hh.not_ge
    have hr : Room (n+1) C C Y := by
      unfold Room
      rw [sub_self,zero_add,Nat.cast_succ]
      exact low
    rcases live with eq|long
    · subst Y
      have hb : ((n+1:ℕ):ℝ)*p C ≤ 2 := by
        rw [Nat.cast_succ,mul_comm]
        simpa using low
      have hn := allShort (n+2) (n+1) (by omega) A C ho he.ge hb
      rw [F_eq _ hn]
      exact F_nonneg _ _ _
    · have hp : Played C Y := ⟨by unfold s; linarith only [long.1,long.2], long.1⟩
      exact loss_all (allShort (n+2)) (by omega) ho he hp hr
  exact hw.not_ge (test n A C Y he hs r live high hy hw')

theorem compare_all (test : OneWin) (n : ℕ) : Compare n := by
  induction n with
  | zero =>
    intro A C Y he _ _
    rw [F,F,G_zero,G_zero,he]
  | succ n ih => exact step ih test

theorem sufficient (test : OneWin) : ConjectureB := by
  intro n a b c d ha hb hc hd ho he
  exact sub_nonneg.mp (ordered (compare_all test n) (A:=⟨a,b,ha,hb⟩)
    (Y:=⟨c,d,hc,hd⟩) ho he)

end
end BerryUniform.Integral
