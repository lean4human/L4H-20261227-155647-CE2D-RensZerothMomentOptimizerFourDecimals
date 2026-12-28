import PackedStream
namespace RensLocation
open Finset

def rowVal (L : ℕ) (y : ℕ → ℕ) (i d p : ℕ) : ℤ :=
  (d : ℤ) - ↑((2*p + L*(2*i+1))*y i)

def remPiece (e L : ℕ) (y : ℕ → ℕ) (i d p : ℕ) :=
  if i = 0 then 0 else rowCeil (rowVal L y i d p) e i

def rollingRem (b z S T t n M L : ℕ) (y : ℕ → ℕ) :=
  rolling b (intKernel S T t) (remPiece (fastError n M y) L y)
    0 (z/b^(4*n)) 0 (2*n) + tailCeil S T t n (sumN y n)

lemma rollingRem_eq (b z S T t n M L : ℕ) (y : ℕ → ℕ) :
    rollingRem b z S T t n M L y = codeRem b z S T t n M L y := by
  unfold rollingRem codeRem
  rw [show rolling b (intKernel S T t) (remPiece (fastError n M y) L y)
    0 (z/b^(4*n)) 0 (2*n) = _ from
    rolling_eq b (intKernel S T t) (remPiece (fastError n M y) L y) 0 (z/b^(4*n)) (2*n)]
  simp only [remPiece,rowVal,codeRow,runningSum,digitsAt,Nat.zero_add,
    Nat.div_div_eq_div_mul,← pow_add,sumN_eq]
end RensLocation
