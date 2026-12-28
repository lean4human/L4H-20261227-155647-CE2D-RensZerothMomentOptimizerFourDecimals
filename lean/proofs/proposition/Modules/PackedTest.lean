import PackedRows
namespace RensLocation

def codeDot (b z S T t n L : ℕ) (y : ℕ → ℕ) :=
  sumZ (fun i => (y i:ℤ)*codeRow b z S T t n L y i) n

def codeRem (b z S T t n M L : ℕ) (y : ℕ → ℕ) :=
  let r := codeRow b z S T t n L y
  let e := fastError n M y
  sumN (fun i => if i = 0 then 0 else rowCeil (r i) e i) (2*n) +
    tailCeil S T t n (sumN y n)

lemma codeTest {b S T t n L M : ℕ} {y : ℕ → ℕ}
    (htt : T ≤ t) (hy : ∀ j, y j ≤ M) (hb : 2*n*(M*S) < b)
    (z : ℕ) (hz : z = productCode b n y (intKernel S T t))
    (cert : (codeDot b z S T t n L y + (fastError n M y:ℤ)*↑(sumN y n)) *
      (3*(L:ℤ)-2*S) + 3*(codeRem b z S T t n M L y:ℤ) ≤ 0) :
    (fastDot S T t n L y + (fastError n M y:ℤ)*↑(sumN y n)) *
      (3*(L:ℤ)-2*S) + 3*(fastRem S T t n M L y:ℤ) ≤ 0 := by
  have e (i : ℕ) (hi : i < 2*n) :
      codeRow b z S T t n L y i = fastRow S T t n L y i := by
    rw [hz,codeRow_eq htt hy hb i hi]
  have d : codeDot b z S T t n L y = fastDot S T t n L y := by
    unfold codeDot fastDot
    rw [sumZ_eq,sumZ_eq]
    apply Finset.sum_congr rfl
    intro i hi
    rw [e i (by have := Finset.mem_range.mp hi; omega)]
  have r : codeRem b z S T t n M L y = fastRem S T t n M L y := by
    unfold codeRem fastRem
    dsimp only
    simp only [sumN_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [e i (Finset.mem_range.mp hi)]
  rwa [d,r] at cert
end RensLocation
