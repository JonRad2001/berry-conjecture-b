import BerryB.ShiftCross

/-!
Two assignments of the same observations. The determinant calculation
is due to Liuning Peng, following the matched-history comparison in R3.
Only the failure branch immediately leaving the good region needs a test.
-/

namespace BerryUniform.Shift
noncomputable section

structure Pair (X Y A C : Arm) (i k : ℕ) : Prop where
  ms : s A = s X+i
  mt : s C = s Y+i
  left : A.a = X.a+k
  right : C.a = Y.a+k

structure Base (X Y : Arm) : Prop where
  order : s X ≤ s Y
  same : p X = p Y

variable {X Y A B C Z : Arm} {i j k l n h : ℕ}

lemma Pair.empty (X Y : Arm) : Pair X Y X Y 0 0 := by
  constructor <;> simp
lemma Pair.win (a : Pair X Y A C i k) : Pair X Y (W A) (W C) (i+1) (k+1) := by
  constructor
  · rw [sW,a.ms];push_cast;ring
  · rw [sW,a.mt];push_cast;ring
  · change A.a+1 = _
    rw [a.left];push_cast;ring
  · change C.a+1 = _
    rw [a.right];push_cast;ring
lemma Pair.fail (a : Pair X Y A C i k) : Pair X Y (D A) (D C) (i+1) k := by
  constructor
  · rw [sD,a.ms];push_cast;ring
  · rw [sD,a.mt];push_cast;ring
  · exact a.left
  · exact a.right
lemma Pair.first (X Y : Arm) : Pair X Y (W X) (W Y) 1 1 := (empty X Y).win

lemma Pair.lead (a : Pair X Y A C i k) (b : Base X Y) :
    (p A-p Y)*s A = k-p Y*i ∧ (p C-p Y)*s C = k-p Y*i := by
  have hh : p Y*s X=X.a := by rw [← b.same,ps]
  constructor
  · rw [sub_mul,ps,a.left,a.ms]
    linarith only [hh]
  · rw [sub_mul,ps,a.right,a.mt]
    linarith only [ps Y]

lemma Pair.above (a : Pair X Y A C i k) (b : Base X Y) (good : p Y*i ≤ k) :
    p Y ≤ p A := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ (s_pos A)
  rw [(a.lead b).1]
  exact sub_nonneg.mpr good

lemma Pair.below (a : Pair X Y A C i k) (b : Base X Y) (bad : (k:ℝ) < p Y*i) :
    p C < p Y := by
  apply sub_neg.mp
  apply neg_of_mul_neg_left _ (s_pos C).le
  rw [(a.lead b).2]
  exact sub_neg.mpr bad

lemma Pair.order (a : Pair X Y A C i k) (b : Base X Y) (good : p Y*i ≤ k) : p C ≤ p A := by
  obtain ⟨hl,hr⟩ := a.lead b
  have h : s A ≤ s C := by rw [a.ms,a.mt]; exact add_le_add b.order le_rfl
  apply le_of_mul_le_mul_right _ (s_pos C)
  linarith only [hl,hr,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (a.above b good))]

lemma det_nat {r : ℝ} (bad : (k:ℝ) < r*i) (good : r*j ≤ l)
    (hj : 0 < j) : (1:ℝ) ≤ l*(i:ℝ)-k*(j:ℝ) := by
  have e : (k:ℝ)*j < (l:ℝ)*i := by
    linarith only [mul_lt_mul_of_pos_right bad (Nat.cast_pos.mpr hj),
      mul_le_mul_of_nonneg_right good (Nat.cast_nonneg i)]
  have et : k*j < l*i := by exact_mod_cast e
  have es : (k:ℝ)*j+1 ≤ (l:ℝ)*i := by exact_mod_cast et
  linarith only [es]

lemma Pair.apart (a : Pair X Y A C i k) (b : Pair X Y B Z j l) (o : Base X Y)
    (bad : (k:ℝ) < p Y*i) (good : p Y*j ≤ l) (hj : 0 < j) : Apart C B := by
  have left := (b.lead o).1
  have right := (a.lead o).2
  rw [sub_mul,ps] at left right
  have hh : B.a*s C-C.a*s B = ((l:ℝ)-p Y*j)*s C+(p Y*i-k)*s B := by
    linarith only [congrArg (· * s C) left,congrArg (· * s B) right]
  rw [Apart,hh,a.mt,b.ms]
  linarith only [det_nat bad good hj,
    mul_nonneg (sub_nonneg.mpr good) (s_pos Y).le,
    mul_nonneg (sub_nonneg.mpr bad.le) (s_pos X).le]

/-- Only the immediate crossing from a positive success count.
No comparison of negative parts is requested. -/
def Drop (n : ℕ) (X Y : Arm) : Prop :=
  ∀ {A C B Z : Arm} {i k j l h : ℕ}, Pair X Y A C i k → Pair X Y B Z j l →
    0 < k → k ≤ i → l ≤ j → p Y*i ≤ k → (k:ℝ) < p Y*(i+1) →
    p Y*j ≤ l → h+1+i+j ≤ n → J h (D C) B ≤ J h (D A) Z

lemma dropped (o : Base X Y) (bud : Budget (p Y) (n+s X-s Y)) : Drop n X Y := by
  intro A C B Z i k j l h a b hk _ _ _ bad good time
  have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
  have bad' : (k:ℝ) < p Y * ((i+1:ℕ):ℝ) := by simpa using bad
  have hb := bud _ (hh.trans_lt bad')
  push_cast at hb
  have tm : (h:ℝ)+1+i+j ≤ n := by exact_mod_cast time
  have ht : h+s B-s (D C) ≤ 3 := by rw [sD,a.mt,b.ms];linarith only [hb,tm]
  suffices G h (D C) B ≤ 0 from max_le (this.trans (J_nonneg _ _ _)) (J_nonneg _ _ _)
  rcases Nat.eq_zero_or_pos j with hj|hj
  · have hm : s B ≤ s (D C) := by
      rw [sD,b.ms,a.mt,hj,Nat.cast_zero]
      linarith only [o.order,Nat.cast_nonneg (α:=ℝ) i]
    rw [G_swap]
    exact neg_nonpos.mpr (finite hm ((a.fail.below o bad').le.trans (b.above o good))
      (by linarith only [ht]))
  exact crossed (a.fail.apart b o bad' good hj) ht

end
end BerryUniform.Shift
