import BerryB.Quantitative

/-!
A one-sided test for Berry B. It suffices to compare one expected positive
part with the lesser of the two expected positive parts at a higher
concentration. The test itself remains an open sufficient condition.
-/

namespace BerryUniform.Minimum

open OMA.S_finance_berry_two_armed_bandit

noncomputable section

/-- Either the comparator has the rival's mean, or the rival has at least
one additional success. The rival never has fewer failures. -/
structure Range (C Y : Arm) : Prop where
  mass : s C ≤ s Y
  mean : p C ≤ p Y
  failures : C.b ≤ Y.b
  shape : p C = p Y ∨ C.a + 1 ≤ Y.a

variable {A C X Y : Arm} {n : ℕ} {ε : ℝ}

lemma Range.self (C : Arm) : Range C C := ⟨le_rfl, le_rfl, le_rfl, .inl rfl⟩

lemma shape_le (h : p A ≤ p C) (hs : s A ≤ s C) : A.a ≤ C.a := by
  rw [← ps A, ← ps C]
  exact mul_le_mul h hs (s_pos A).le (p_nonneg C)

lemma failure_le (h : p A = p C) (hs : s A ≤ s C) : A.b ≤ C.b := by
  have hx := mul_le_mul_of_nonneg_left hs (q_nonneg C)
  have he : p C * s A = A.a := by rw [← h,ps]
  linarith only [hx,he,ps C,show s A = A.a+A.b from rfl,show s C = C.a+C.b from rfl]

lemma Range.left (r : Range C Y) (h : p A = p C) (hs : s A ≤ s C) : Range A Y := by
  refine ⟨hs.trans r.mass,h.le.trans r.mean,(failure_le h hs).trans r.failures,?_⟩
  rcases r.shape with h₁|h₁
  · exact .inl (h.trans h₁)
  · exact .inr ((add_le_add_left (shape_le h.le hs) 1).trans h₁)

lemma Range.win (r : Range C Y) : Range C (W Y) := by
  exact ⟨by rw [sW]; linarith only [r.mass], r.mean.trans (p_ltW Y).le,
    r.failures, .inr (add_le_add_left (shape_le r.mean r.mass) 1)⟩

lemma Range.fail (r : Range C Y) (h : p C ≤ p (D Y)) : Range C (D Y) := by
  refine ⟨by rw [sD]; linarith only [r.mass], h,
    r.failures.trans (le_add_of_nonneg_right zero_le_one), .inr ?_⟩
  rcases r.shape with h₁|h₁
  · linarith only [h,h₁,pD_lt Y]
  · exact h₁

/-- Lesser of the two expectations in the exchange identity. -/
def shared (n : ℕ) (C Y : Arm) : ℝ := min (posAvg n C Y) (negAvg n C Y)

lemma shared_eq (n : ℕ) (C Y : Arm) :
    shared n C Y = negAvg n C Y - F (n+1) C Y := by
  rw [shared,F,G_succ]
  rcases le_total (posAvg n C Y) (negAvg n C Y) with h|h
  · rw [min_eq_left h,max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr h))]
    ring
  · rw [min_eq_right h,max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr h)),sub_zero]

lemma neg_swap (n : ℕ) (C Y : Arm) : negAvg n C Y = posAvg n Y C := by
  rw [negAvg,posAvg,F_swap,F_swap]

lemma shared_symm (n : ℕ) (C Y : Arm) : shared n C Y = shared n Y C := by
  rw [shared,shared,neg_swap,neg_swap,min_comm]

def Loss (n : ℕ) : Prop :=
  ∀ A C Y : Arm, p A = p C → s A ≤ s C → Range C Y → F n A Y ≤ F n C Y

def Local (ε : ℝ) : Prop :=
  ∀ (m : ℕ) (A C Y : Arm), p A = p C → s A < s C → s C ≤ s A + ε →
    Range C Y → F (m+1) C Y < F (m+1) A Y →
    shared m C Y ≤ posAvg m A Y

lemma ordered (h : Loss n) (ho : s A ≤ s Y) (he : p Y ≤ p A) : 0 ≤ G n A Y := by
  obtain ⟨X,hs,hp,ha,hb⟩ := lower_arm he
  have t := h X Y Y hp (hs.le.trans ho) (Range.self Y)
  have hs' : G n Y Y = 0 := by linarith only [G_swap n Y Y]
  rw [F_eq n hs'.ge,F] at t
  exact (neg_nonpos.mp ((le_max_left _ _).trans t)).trans (G_mono n Y ha hb)

lemma cost (h : Loss n) (he : p A = p C) (ho : s A ≤ s C) (r : Range C Y) :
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

lemma payment (h : Loss n) (he : p A = p C) (ho : s A ≤ s C) (r : Range C Y)
    (hh : F (n+1) C Y < F (n+1) A Y) : posAvg n A Y < shared n C Y := by
  have hp := (F_nonneg (n+1) C Y).trans_lt hh
  have hn : G (n+1) A Y < 0 := by
    by_contra! h'
    rw [F_eq _ h'] at hp
    exact lt_irrefl _ hp
  have hw : F (n+1) A Y = negAvg n A Y - posAvg n A Y := by
    rw [F,max_eq_left (neg_nonneg.mpr hn.le),G_succ,neg_sub]
  rw [shared_eq]
  linarith only [hh,hw,cost h he ho r]

def along (A : Arm) (z : ℝ) : Arm :=
  ⟨p A * max (s A) z,(1-p A) * max (s A) z,
    mul_pos (p_pos A) ((s_pos A).trans_le (le_max_left _ _)),
    mul_pos (q_pos A) ((s_pos A).trans_le (le_max_left _ _))⟩

lemma mass_along {z : ℝ} (h : s A ≤ z) : s (along A z) = z := by
  unfold along s
  dsimp only
  unfold s at h
  rw [max_eq_right h]
  ring

lemma p_along (A : Arm) (z : ℝ) : p (along A z) = p A := by
  have h : s (along A z) = max (s A) z := by unfold along s; dsimp only; ring
  have hh : 0 < max (s A) z := (s_pos A).trans_le (le_max_left _ _)
  rw [p,h]
  exact mul_div_cancel_right₀ _ hh.ne'

lemma same (he : p A = p C) (hs : s A = s C) : A = C := by
  have ha : A.a = C.a := by rw [← ps A,he,hs,ps]
  have hb : A.b = C.b := by unfold s at hs; linarith only [hs,ha]
  cases A
  cases C
  congr

lemma step (h : Loss n) (test : Local ε) (hε : 0 < ε) : Loss (n+1) := by
  intro A C Y he ho r
  obtain ⟨k,hk⟩ := exists_nat_gt ((s C-s A)/ε)
  have hgap := (div_lt_iff₀ hε).mp hk
  clear hk
  induction k generalizing A with
  | zero => simp only [Nat.cast_zero,zero_mul] at hgap; linarith only [ho,hgap]
  | succ k ih =>
    rcases ho.eq_or_lt with hsame|hs
    · rw [same he hsame]
    rcases le_or_gt (s C) (s A+ε) with near|far
    · exact le_of_not_gt fun hh => (payment h he ho r hh).not_ge (test n A C Y he hs near r hh)
    let M := along A (s A+ε)
    have hM : s M = s A+ε := mass_along (by linarith)
    have hp : p M = p A := p_along A _
    have hl : s A < s M := by linarith only [hM,hε]
    have hr : s M ≤ s C := hM.le.trans far.le
    have rr := r.left (hp.trans he) hr
    refine le_trans ?_ (ih (A:=M) (hp.trans he) hr ?_)
    · exact le_of_not_gt fun hh => (payment h hp.symm hl.le rr hh).not_ge
        (test n A M Y hp.symm hl hM.le rr hh)
    · rw [Nat.cast_succ] at hgap
      linarith only [hgap,hM]

theorem loss_all (test : Local ε) (hε : 0 < ε) (n : ℕ) : Loss n := by
  induction n with
  | zero =>
    intro A C Y he _ _
    rw [F,F,G_zero,G_zero,he]
  | succ n ih => exact step ih test hε

theorem sufficient (test : Local ε) (hε : 0 < ε) : ConjectureB := by
  intro n a b c d ha hb hc hd ho he
  exact sub_nonneg.mp (ordered (loss_all test hε n) (A:=⟨a,b,ha,hb⟩)
    (Y:=⟨c,d,hc,hd⟩) ho he)

end
end BerryUniform.Minimum
