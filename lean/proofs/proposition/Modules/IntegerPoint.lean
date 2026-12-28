import IntegerLower
import IntegerTail
import CombineCert
namespace RensLocation
open Finset

def mainZ (S T t n M L : ℕ) (y : ℕ → ℕ) : ℤ :=
  dotZ n y (rowZ S T t n L y) + (errN n M y : ℤ)*↑(∑ i ∈ range n, y i)

def remainderN (S T t n M L : ℕ) (y : ℕ → ℕ) : ℕ :=
  (∑ i ∈ (range (2*n)).erase 0, rowCeil (rowZ S T t n L y i) (errN n M y) i) +
    tailCeil S T t n (∑ i ∈ range n, y i)

def passes (S T t n M L : ℕ) (y : ℕ → ℕ) : Prop :=
  mainZ S T t n M L y * (3*(L:ℤ)-2*S) + 3*(remainderN S T t n M L y:ℤ) ≤ 0

theorem integerPoint {S T t n M L : ℕ} (hs : 0 < S) (ht : 0 < T) (hp : 0 < t)
    (hn : 0 < n) (hl : 2*S < 3*L) (y : ℕ → ℕ)
    (bound : ∀ j, y j ≤ M) (hy : ∀ j, n ≤ j → y j = 0) (h0 : y 0 = S)
    (cert : passes S T t n M L y) (N : ℕ) (x : ℕ → ℝ) :
    form (range N) ((t:ℝ)/T) ((L:ℝ)/S) x ≤ 0 := by
  have hs' : (0:ℝ) < S := by exact_mod_cast hs
  have hl' : 2*(S:ℝ) < 3*L := by exact_mod_cast hl
  have hL : (2:ℝ)/3 < (L:ℝ)/S := by rw [lt_div_iff₀ hs']; linarith only [hl']
  refine pointTest hs ht hp (by positivity : 0 ≤ (M:ℝ)/S) hL hn
    (scaled S y) (scaledBound bound) (scaledSupport hy)
    (by unfold scaled; rw [h0,div_self hs'.ne']) ?_ N x
  dsimp only
  refine combineCert (a:=(mainZ S T t n M L y:ℝ)) (b:=(remainderN S T t n M L y:ℝ))
    hs' hl' ?_ ?_ ?_
  · rw [scaledDot,scaledError,scaledSum,div_mul_div_comm,← pow_succ,← add_div]
    unfold mainZ
    push_cast
    rfl
  · unfold remainderN
    rw [Nat.cast_add,add_div,Nat.cast_sum,← divideSum,scaledSum,scaledError]
    refine add_le_add (sum_le_sum fun i _ => ?_) (upperTail hs ht hn _)
    rw [scaledRow]
    exact upperRow _ _ _
  · unfold passes at cert
    exact_mod_cast cert
end RensLocation
