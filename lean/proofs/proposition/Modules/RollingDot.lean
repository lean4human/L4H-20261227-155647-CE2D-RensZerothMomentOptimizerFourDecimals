import PackedStream
namespace RensLocation
open Finset
def rollingInt (b : ℕ) (q : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℤ)
    (a z p : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => f a (z%b) p + rollingInt b q f (a+1) (z/b) (p+q (a+1)) n

lemma rollingInt_eq (b : ℕ) (q : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℤ)
    (a z n : ℕ) :
    rollingInt b q f a z (runningSum q a) n =
      ∑ i ∈ range n, f (a+i) (digitsAt b z i) (runningSum q (a+i)) := by
  induction n generalizing a z with
  | zero => simp [rollingInt]
  | succ n ih =>
    have r : runningSum q a + q (a+1) = runningSum q (a+1) := by rw [runningSum,runningSum,sumN]
    rw [rollingInt,r,ih,sum_range_succ',add_comm]
    simp only [digitsAt,pow_zero,Nat.div_one,Nat.add_zero,pow_succ',Nat.div_div_eq_div_mul,
      Nat.add_assoc,Nat.add_comm 1]
def weighted (L : ℕ) (y : ℕ → ℕ) (i d p : ℕ) : ℤ :=
  (y i : ℤ)*((d : ℤ) - ↑((2*p+L*(2*i+1))*y i))

def rollingDot (b z S T t n L : ℕ) (y : ℕ → ℕ) :=
  rollingInt b (intKernel S T t) (weighted L y) 0 (z/b^(4*n)) 0 n

lemma rollingDot_eq (b z S T t n L : ℕ) (y : ℕ → ℕ) :
    rollingDot b z S T t n L y = codeDot b z S T t n L y := by
  unfold rollingDot codeDot
  rw [show rollingInt b (intKernel S T t) (weighted L y)
    0 (z/b^(4*n)) 0 n = _ from
    rollingInt_eq b (intKernel S T t) (weighted L y) 0 (z/b^(4*n)) n]
  simp only [weighted,codeRow,runningSum,digitsAt,Nat.zero_add,
    Nat.div_div_eq_div_mul,← pow_add,sumZ_eq]
end RensLocation
