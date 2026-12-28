import IntegerRows
namespace RensLocation
open Finset

def rowCeil (r : ℤ) (e i : ℕ) := (r.natAbs+e)^2/(2*i+1)+1
def tailCeil (S T t n u : ℕ) := 25*t^2*u^2*S^2/(8*T^2*(2*n-1)^4)+1

lemma floorUp (a d : ℕ) (hd : 0 < d) : (a:ℝ)/d ≤ (↑(a/d+1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd : (0:ℝ) < d)]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (a/d))).le

lemma upperRow {S : ℕ} (r : ℤ) (e i : ℕ) :
    (|(r:ℝ)/S^2|+(e:ℝ)/S^2)^2 / w i ≤ (rowCeil r e i:ℝ)/S^4 := by
  have p := floorUp ((r.natAbs+e)^2) (2*i+1) (by omega)
  unfold rowCeil w
  rw [abs_div,abs_of_nonneg (sq_nonneg (S:ℝ)),← add_div,div_pow,← pow_mul,
    div_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow,
    Nat.cast_natAbs,Int.cast_abs] using p

lemma upperTail {S T t n : ℕ} (hs : 0 < S) (ht : 0 < T) (hn : 0 < n)
    (u : ℕ) :
    25*((t:ℝ)/T)^2*((u:ℝ)/S)^2 / (8*(↑(2*n-1 : ℕ) : ℝ)^4) ≤
    (tailCeil S T t n u:ℝ)/S^4 := by
  have hp : 0 < 2*n-1 := by omega
  have a := floorUp (25*t^2*u^2*S^2) (8*T^2*(2*n-1)^4) (by positivity)
  unfold tailCeil
  refine le_trans ?_ (div_le_div_of_nonneg_right a (by positivity : (0:ℝ) ≤ S^4))
  push_cast
  apply le_of_eq
  field_simp
end RensLocation
