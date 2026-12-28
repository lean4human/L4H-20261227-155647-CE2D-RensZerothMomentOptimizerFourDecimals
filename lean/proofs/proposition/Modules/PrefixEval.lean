import PackedTest
namespace RensLocation

def suffixRow (b z S T t n L : ℕ) (y : ℕ → ℕ) (i : ℕ) : ℤ :=
  let p := if i < n then sumN (fun j => intKernel S T t (j+1)) i else 0
  (digitsAt b z (4*n+i) : ℤ) - ↑((2*p+L*(2*i+1))*y i)

lemma suffix_eq {b z S T t n L : ℕ} {y : ℕ → ℕ}
    (hy : ∀ i, n ≤ i → y i = 0) :
    suffixRow b z S T t n L y = codeRow b z S T t n L y := by
  funext i
  unfold suffixRow codeRow
  by_cases h : i < n
  · rw [ite_eq_left h]
  · simp [hy i (Nat.le_of_not_gt h)]

def suffixRem (b z S T t n M L : ℕ) (y : ℕ → ℕ) :=
  let r := suffixRow b z S T t n L y
  let e := fastError n M y
  sumN (fun i => if i = 0 then 0 else rowCeil (r i) e i) (2*n) +
    tailCeil S T t n (sumN y n)

lemma suffixRem_eq {b z S T t n M L : ℕ} {y : ℕ → ℕ}
    (hy : ∀ i, n ≤ i → y i = 0) :
    suffixRem b z S T t n M L y = codeRem b z S T t n M L y := by
  unfold suffixRem codeRem
  rw [suffix_eq hy]
end RensLocation
