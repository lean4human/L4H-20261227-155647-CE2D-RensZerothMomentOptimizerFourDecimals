import IntegerPoint
import FastRows
namespace RensLocation
open Finset

def fastRem (S T t n M L : ℕ) (y : ℕ → ℕ) :=
  let r := fastRow S T t n L y
  let e := fastError n M y
  sumN (fun i => if i = 0 then 0 else rowCeil (r i) e i) (2*n) +
    tailCeil S T t n (sumN y n)

lemma fastRem_eq (S T t n M L : ℕ) (y : ℕ → ℕ) :
    fastRem S T t n M L y = remainderN S T t n M L y := by
  unfold fastRem remainderN fastError errN
  dsimp only
  rw [fastRow_eq,sumN_eq,sumN_eq]
  congr 1
  have eq (s : Finset ℕ) (f : ℕ → ℕ) :
      (∑ i ∈ s, if i = 0 then 0 else f i) = ∑ i ∈ s.erase 0, f i := by
    by_cases h : 0 ∈ s
    · rw [← sum_erase_add _ _ h, ite_eq_left rfl, add_zero]
      exact sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
    · rw [erase_eq_of_notMem h]
      exact sum_congr rfl fun i hi => ite_eq_right (fun e : i = 0 => h (e ▸ hi))
  exact eq _ _

theorem fastUpper {S T t n M L : ℕ} (hs : 0 < S) (ht : 0 < T) (hp : 0 < t)
    (hn : 0 < n) (hl : 2*S < 3*L) (y : ℕ → ℕ)
    (bound : ∀ j, y j ≤ M) (hy : ∀ j, n ≤ j → y j = 0) (h0 : y 0 = S)
    (cert : (fastDot S T t n L y + (fastError n M y:ℤ)*↑(sumN y n)) *
      (3*(L:ℤ)-2*S) + 3*(fastRem S T t n M L y:ℤ) ≤ 0)
    (N : ℕ) (x : ℕ → ℝ) : form (range N) ((t:ℝ)/T) ((L:ℝ)/S) x ≤ 0 := by
  refine integerPoint hs ht hp hn hl y bound hy h0 ?_ N x
  rw [fastRem_eq] at cert
  unfold fastDot fastError at cert
  rw [sumN_eq,sumZ_eq,fastRow_eq] at cert
  exact cert
end RensLocation
