import PackedConv
namespace RensLocation
open Finset

def mirrorVec (y : ℕ → ℕ) (n a : ℕ) := if a < n then y (n-1-a) else y (a-n)
def mirrorKernel (q : ℕ → ℕ) (n k : ℕ) :=
  if k ≤ 6*n then q (max k (3*n) - min k (3*n)) else 0

lemma extract_conv (y q : ℕ → ℕ) (n i : ℕ) (hi : i < 2*n) :
    convolution (mirrorVec y n) (mirrorKernel q n) (2*n) (4*n+i) =
    sumN (fun j => (q (max i j-min i j) + q (i+j+1))*y j) n := by
  rw [sumN_eq,convolution,show 2*n = n+n by omega,sum_range_add]
  rw [← sum_range_reflect (fun a => mirrorVec y n a * slide (mirrorKernel q n) a (4*n+i)) n]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  have a : mirrorVec y n (n-1-j) = y j := by
    rw [mirrorVec,ite_eq_left (by omega),show n-1-(n-1-j)=j by omega]
  have b : mirrorVec y n (n+j) = y j := by
    simp [mirrorVec]
  have c : slide (mirrorKernel q n) (n-1-j) (4*n+i) = q (i+j+1) := by
    rw [slide,ite_eq_left (by omega),mirrorKernel,ite_eq_left (by omega)]
    congr 1
    omega
  have d : slide (mirrorKernel q n) (n+j) (4*n+i) = q (max i j-min i j) := by
    rw [slide,ite_eq_left (by omega),mirrorKernel,ite_eq_left (by omega)]
    congr 1
    omega
  rw [a,b,c,d]
  ring
end RensLocation
