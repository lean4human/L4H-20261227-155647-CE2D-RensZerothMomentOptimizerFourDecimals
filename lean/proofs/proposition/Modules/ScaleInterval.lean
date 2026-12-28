import IntervalTest
namespace RensLocation

lemma gridGap {S T a b l r P : ℕ} (hs : 0 < S) (ht : 0 < T) (hab : a < b)
    (test : 5*S*(b-a)^2 < (P-max l r)*a^2) :
    5*((b:ℝ)/T-(a:ℝ)/T)^2 <
      ((P:ℝ)/S-max ((l:ℝ)/S) ((r:ℝ)/S))*((a:ℝ)/T)^2 := by
  have hp : max l r ≤ P := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le,zero_mul] at test
    omega
  have s : (0:ℝ) < S := by exact_mod_cast hs
  have t : (0:ℝ) < T := by exact_mod_cast ht
  have h : 5*(S:ℝ)*((b:ℝ)-a)^2 < ((P:ℝ)-max (l:ℝ) (r:ℝ))*(a:ℝ)^2 := by
    have h' := (Nat.cast_lt (α:=ℝ)).mpr test
    push_cast [Nat.cast_sub hab.le,Nat.cast_sub hp] at h'
    exact h'
  have e : max ((l:ℝ)/S) ((r:ℝ)/S) = max (l:ℝ) (r:ℝ)/S := by
    rcases le_total (l:ℝ) (r:ℝ) with le|le
    · rw [max_eq_right le,max_eq_right (div_le_div_of_nonneg_right le s.le)]
    · rw [max_eq_left le,max_eq_left (div_le_div_of_nonneg_right le s.le)]
  rw [e,← sub_div,← sub_div]
  field_simp
  linarith only [h]

def covers (P a b : ℝ) : Prop := ∀ x, a ≤ x → x ≤ b → pointBound x P

lemma glue {P a b c : ℝ} (l : covers P a b) (r : covers P b c) : covers P a c := by
  intro x hx hy
  rcases le_total x b with h|h
  · exact l x hx h
  · exact r x h hy

theorem edge {S T a b l r P : ℕ} (hs : 0 < S) (ht : 0 < T)
    (ha : 0 < a) (hab : a < b)
    (left : pointBound ((a:ℝ)/T) ((l:ℝ)/S)) (right : pointBound ((b:ℝ)/T) ((r:ℝ)/S))
    (test : 5*S*(b-a)^2 < (P-max l r)*a^2) :
    covers ((P:ℝ)/S) ((a:ℝ)/T) ((b:ℝ)/T) :=
  intervalTest (by positivity)
    ((div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < T)).mpr (by exact_mod_cast hab))
    left right (gridGap hs ht hab test)
end RensLocation
