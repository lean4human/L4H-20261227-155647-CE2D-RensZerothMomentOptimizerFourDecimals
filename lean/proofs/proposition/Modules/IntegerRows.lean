import LowerPoint
namespace RensLocation
open Finset

def rowZ (S T t n L : ℕ) (y : ℕ → ℕ) (i : ℕ) : ℤ :=
  let q := intKernel S T t
  (↑(∑ j ∈ range n, (q (max i j-min i j) + q (i+j+1))*y j) : ℤ) -
    ↑((2*(∑ j ∈ Icc 1 i, q j) + L*(2*i+1))*y i)

def errN (n M : ℕ) (y : ℕ → ℕ) := 2*(∑ i ∈ range n, y i)+2*n*M
def dotZ (n : ℕ) (y : ℕ → ℕ) (r : ℕ → ℤ) := ∑ i ∈ range n, (y i : ℤ)*r i
noncomputable def scaled (S : ℕ) (y : ℕ → ℕ) (j : ℕ) := (y j : ℝ)/S

lemma divideSum (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i/c) = (∑ i ∈ s, f i)/c := by
  simp only [div_eq_mul_inv,sum_mul]

lemma scaledSum (S n : ℕ) (y : ℕ → ℕ) :
    (∑ j ∈ range n, |scaled S y j|) = (↑(∑ j ∈ range n, y j) : ℝ)/S := by
  have e (i : ℕ) : |scaled S y i| = (y i:ℝ)/S := abs_of_nonneg (by unfold scaled; positivity)
  simp_rw [e]
  rw [divideSum,Nat.cast_sum]

lemma scaledError (S n M : ℕ) (y : ℕ → ℕ) :
    errorBudget S n (scaled S y) ((M:ℝ)/S) = (errN n M y : ℝ)/S^2 := by
  unfold errorBudget errN
  rw [scaledSum]
  push_cast
  simp only [div_eq_mul_inv]
  ring

lemma scaledRow (S T t n L : ℕ) (y : ℕ → ℕ) (i : ℕ) :
    approxRow n (kernelTable S T t) ((L:ℝ)/S) (scaled S y) i =
      (rowZ S T t n L y i : ℝ)/S^2 := by
  let q := intKernel S T t
  have item (j : ℕ) :
      rounded (kernelTable S T t) i j * scaled S y j =
        ((q (max i j-min i j):ℝ) + q (i+j+1))*y j/S^2 := by
    unfold rounded kernelTable scaled q
    simp only [div_eq_mul_inv]
    ring
  unfold approxRow
  simp_rw [item]
  unfold kernelTable rowZ w q scaled
  rw [divideSum,divideSum]
  push_cast
  simp only [div_eq_mul_inv]
  ring

lemma scaledDot (S T t n L : ℕ) (y : ℕ → ℕ) :
    (∑ i ∈ range n, scaled S y i *
      approxRow n (kernelTable S T t) ((L:ℝ)/S) (scaled S y) i) =
      (dotZ n y (rowZ S T t n L y):ℝ)/S^3 := by
  simp_rw [scaledRow]
  unfold dotZ scaled
  rw [Int.cast_sum,← divideSum]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  simp only [div_eq_mul_inv]
  ring
end RensLocation
