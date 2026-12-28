import PackedRows
namespace RensLocation
open Finset

def packTree (b : ℕ) (f : ℕ → ℕ) (a n : ℕ) : ℕ → ℕ
  | 0 => nested b f a n
  | h+1 =>
      let k := n/2
      packTree b f a k h + b^k * packTree b f (a+k) (n-k) h

lemma packTree_eq (b : ℕ) (f : ℕ → ℕ) (a n h : ℕ) :
    packTree b f a n h = packed b (fun i => f (a+i)) n := by
  induction h generalizing a n with
  | zero => rw [packTree,nested_eq]
  | succ h ih =>
    rw [packTree]
    rw [ih,ih]
    unfold packed
    conv => rhs; arg 1; rw [← Nat.add_sub_of_le (Nat.div_le_self n 2)]
    rw [sum_range_add,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [Nat.add_assoc,pow_add]
    ring

def treeCode (b n : ℕ) (y q : ℕ → ℕ) :=
  packTree b (mirrorVec y n) 0 (2*n) 7 * packTree b (mirrorKernel q n) 0 (6*n+1) 7

lemma treeCode_eq (b n : ℕ) (y q : ℕ → ℕ) :
    treeCode b n y q = productCode b n y q := by
  simp only [treeCode,productCode,packTree_eq,nested_eq]
end RensLocation
