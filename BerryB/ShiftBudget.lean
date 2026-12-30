import BerryB.ShiftPotential

/-!
The budget is charged twice per record entry. It is convenient to use
the least integer above the reciprocal mean without any case split.
-/
namespace BerryUniform.Shift
noncomputable section

open OMA.R_finance_berry_two_armed_bandit_R3 (finite_range)
open BerryUniform.Contact (level adjacent_time)
variable {A B C : Arm} {m n h : ℕ} {r t : ℝ}

/-- The bound is t ≤ 2 floor(1/r) + 5. -/
def Budget (r t : ℝ) : Prop :=
  ∀ i : ℕ, 1 < r*i → t ≤ 2*(i:ℝ)+3

lemma Budget.mono {r' t' : ℝ} (b : Budget r t) (u : r' ≤ r) (v : t' ≤ t) : Budget r' t' :=
  fun i hi => v.trans (b i (hi.trans_le (mul_le_mul_of_nonneg_right u (Nat.cast_nonneg i))))

lemma budget_floor (hr : 0 < r) : Budget r t ↔ t ≤ 2*(⌊1/r⌋₊:ℝ)+5 := by
  constructor
  · intro b
    have hh := Nat.lt_floor_add_one (1/r)
    have hu : 1 < r * ((⌊1/r⌋₊+1:ℕ):ℝ) := by
      rw [mul_comm,← div_lt_iff₀ hr]
      simpa only [Nat.cast_add,Nat.cast_one] using hh
    have := b _ hu
    push_cast at this
    linarith
  · intro ht i hi
    have hu : ⌊1/r⌋₊ < i := by
      apply (Nat.floor_lt (by positivity : 0 ≤ 1/r)).mpr
      rw [div_lt_iff₀ hr,mul_comm]
      exact hi
    have hv : (⌊1/r⌋₊:ℝ) + 1 ≤ i := by exact_mod_cast hu
    linarith only [hv,ht]

def Case (n : ℕ) : Prop :=
  ∀ A B : Arm, s A ≤ s B → p B ≤ p A →
    Budget (p B) (n+s A-s B) → 0 ≤ G n A B

def Earlier (n : ℕ) : Prop := ∀ j : ℕ, j < n → Case j

lemma finite (hm : s A ≤ s B) (hp : p B ≤ p A)
    (ht : n+s A-s B ≤ 4) : 0 ≤ G n A B := by
  exact sub_nonneg.mpr (finite_range n A.a A.b B.a B.b A.ha A.hb B.ha B.hb
    hm hp (by unfold s at ht; linarith only [ht]))

/-- The comparison alone uses two fewer units than a two-history crossing. -/
lemma double (hb : Budget (p A) (m+2+s B-s A)) (hy : p (D A) ≤ p B) :
    2*J m (D (W A)) B ≤ J m (W (W A)) B := by
  have hs := s_pos A
  let z := A.a/(s A+2)
  have he : level z (W A) = 1 := by
    rw [level,sW]
    change A.a+1 - z*(s A+1+1) = _
    unfold z
    field_simp
    ring
  have hz : z ≤ p (D A) := by
    rw [pD]
    exact div_le_div_of_nonneg_left A.ha.le (by positivity) (by linarith)
  have he' : z*(s A+2) = A.a := div_mul_cancel₀ _ (by positivity)
  have hu : p (D A)*(s A+1) = A.a := by rw [← sD,ps];rfl
  have cut : ∀ i k : ℕ, i+k = m → ∀ U : Arm, (W A).a ≤ U.a → s U = s (W A)+k →
      level z U ≤ z → J i (D U) B = 0 := by
    intro i k hi U eu es h
    change A.a + 1 ≤ U.a at eu
    rw [sW] at es
    rw [level,es] at h
    have near : 1 ≤ z*(k+1:ℝ) := by linarith only [he',h,eu]
    have hp : p (D U) ≤ p B := by
      refine le_trans ?_ hy
      rw [pD,div_le_iff₀ (by have := s_pos U;positivity),es]
      linarith only [h,he',hu,mul_le_mul_of_nonneg_right hz
        (show 0 ≤ (k:ℝ)+1 by positivity)]
    have ht : 1 < p A * ((k+1:ℕ):ℝ) := by
      push_cast
      exact near.trans_lt (mul_lt_mul_of_pos_right (hz.trans_lt (pD_lt A)) (by positivity))
    have hc := hb _ ht
    push_cast at hc
    have et : (i:ℝ)+k=m := by exact_mod_cast hi
    have bound : i+s B-s (D U) ≤ 1 := by rw [sD,es];linarith only [et,hc]
    rw [J,max_eq_right]
    rcases Nat.eq_zero_or_pos i with ei|ei
    · rw [ei,G_zero]
      exact sub_nonpos.mpr hp
    · have h₁ : 1 ≤ (i:ℝ) := by exact_mod_cast ei
      rw [G_swap]
      exact neg_nonpos.mpr (finite (by linarith only [bound,h₁]) hp (by linarith only [bound]))
  have h := adjacent_time (hz.trans hy) cut (by rw [he]; norm_num)
  rw [he] at h
  linarith only [h]

lemma reserve (ih : Earlier n) (hm : m < n)
    (ha : A.a ≤ B.a) (bud : Budget (p A) (m+1+s B-s A)) :
    Reserve m A B := by
  induction m generalizing A B with
  | zero =>
    rcases le_total (p (D A)) (p B) with h|h
    · exact initial ha h
    obtain ⟨C,_,he,h₁,h₂⟩ := raise_arm h
    exact move h₁ h₂ (by rw [G_zero,he,sub_self])
      (initial (ha.trans h₁) he.ge)
  | succ m ind =>
    push_cast at bud
    have go (C : Arm) (u : A.a ≤ C.a) (v : s C = s B) (w : p (D A) ≤ p C) :
        Reserve (m+1) A C := by
      have b : Budget (p A) (m+2+s C-s A) :=
        bud.mono le_rfl (by rw [v];linarith)
      exact step
        (ind (by omega) (A:=D A) u (b.mono (pD_lt A).le (by rw [sD];linarith)))
        (ind (by omega) (B:=W C) (u.trans (le_add_of_nonneg_right zero_le_one))
          (b.mono le_rfl (by rw [sW];linarith)))
        (ind (by omega) (B:=D C) u (b.mono le_rfl (by rw [sD];linarith)))
        (double b w)
    rcases le_or_gt (p (D A)) (p B) with h|h
    · exact go B ha rfl h
    obtain ⟨C,hv,he,h₁,h₂⟩ := raise_arm h.le
    have mass : s (D A) ≤ s B := by
      apply le_of_mul_le_mul_left _ (p_pos (D A))
      have he' : p (D A) * s (D A) = A.a := ps (D A)
      linarith only [he',ha,ps B,mul_le_mul_of_nonneg_right h.le (s_pos B).le]
    apply move h₁ h₂ _ (go C (ha.trans h₁) hv he.ge)
    apply ih _ hm _ _ (mass.trans_eq hv.symm) he.le
    exact bud.mono (he.le.trans (pD_lt A).le) (by rw [hv]; rw [sD] at mass ⊢;push_cast;linarith)

end
end BerryUniform.Shift
