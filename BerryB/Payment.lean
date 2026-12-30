import BerryB.ShiftCoupling

/-!
Comparison after the two isolated successes. The statement Payment
is H2 of Liuning Peng's proposed reduction in OMA PR 408779, with
only the declaration name changed. See SOURCES.md for the pinned text.
-/

namespace BerryUniform.Shift
noncomputable section

open OMA.S_finance_berry_two_armed_bandit

def Payment : Prop :=
  ∀ (m : ℕ) (x y u v : ℝ), 0 < m → 1 < x → 0 < y → 0 < u → 0 < v →
    x < u → y+1 < v → x/(x+y) ≤ u/(u+v) →
    x/(x+y)*((m:ℝ)+1+(u+v-(x+y))) ≤ 2 →
    2 < (x-1)*(y+m-1) →
    pullSecond m x (y+1) u v < pullFirst m x (y+1) u v →
    pullFirst m x y (u+1) v < pullSecond m x y (u+1) v →
    u/(u+v)*(pullSecond m x y (u+1) v - pullFirst m x y (u+1) v) ≤
      x/(x+y)*(pullFirst m (x+1) y u v - pullSecond m (x+1) y u v)

/-- No relation between the two means or between the two masses
is needed. The comparison at the failed child is allowed to be a tie. -/
theorem payment_bound (m : ℕ) (A B : Arm) (ha : A.a ≤ B.a)
    (bud : Budget (p A) (m+1+s B-s A)) (hd : 0 ≤ G m (D A) B) :
    p B * F m A (W B) ≤ p A * G m (W A) B := by
  have t := reserve (show Earlier (m+1) from fun k _ => shifted k)
    (Nat.lt_succ_self m) ha bud
  rw [Reserve,F_eq m hd,mul_zero,add_zero] at t
  exact (F_cost m A B).trans t

theorem payment : Payment := by
  intro m x y u v _ hx hy hu hv hxu _ _ hb _ hd _
  let A : Arm := ⟨x,y,by linarith only [hx],hy⟩
  let B : Arm := ⟨u,v,hu,hv⟩
  have bud : Budget (p A) (m+1+s B-s A) := by
    intro i hi
    apply le_of_mul_le_mul_left _ (p_pos A)
    change p A*((m:ℝ)+1+(s B-s A)) ≤ 2 at hb
    linarith only [hi,hb,p_pos A]
  have ok : 0 ≤ G m (D A) B := sub_nonneg.mpr hd.le
  have out := payment_bound m A B hxu.le bud ok
  have cost : -G m A (W B) ≤ F m A (W B) := le_max_left _ _
  have bound := (mul_le_mul_of_nonneg_left cost (p_nonneg B)).trans out
  rw [G,neg_sub] at bound
  exact bound

end
end BerryUniform.Shift
