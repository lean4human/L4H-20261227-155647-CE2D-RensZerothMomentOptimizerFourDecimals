import PackedDigits
namespace RensLocation
open Finset

def convolution (f g : ℕ → ℕ) (n k : ℕ) := ∑ a ∈ range n, f a * slide g a k

lemma packed_product {m : ℕ} (b n : ℕ) (f g : ℕ → ℕ)
    (hg : ∀ k, m ≤ k → g k = 0) :
    packed b (convolution f g n) (n+m) = packed b f n * packed b g m := by
  unfold packed convolution
  rw [sum_mul]
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have h := packed_shift (f:=g) (n:=n+m) (a:=a) b hg
    (Nat.add_le_add_right (Nat.le_of_lt (mem_range.mp ha)) m)
  unfold packed at h
  rw [mul_assoc, ← h]
  rw [mul_sum]
  exact sum_congr rfl (fun k _ => mul_assoc _ _ _)

lemma conv_bound {f g : ℕ → ℕ} {n M S : ℕ}
    (hf : ∀ j, f j ≤ M) (hg : ∀ j, g j ≤ S) (k : ℕ) :
    convolution f g n k ≤ n*(M*S) := by
  unfold convolution
  calc
    _ ≤ ∑ _a ∈ range n, M*S := by
      apply sum_le_sum
      intro a _
      apply Nat.mul_le_mul (hf a)
      unfold slide
      split
      · apply hg
      · exact Nat.zero_le _
    _ = _ := by simp

lemma read_product {b n m M S : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ j, f j ≤ M) (hg : ∀ j, g j ≤ S) (hs : ∀ k, m ≤ k → g k = 0)
    (hb : n*(M*S) < b) (i : ℕ) (hi : i < n+m) :
    (packed b f n * packed b g m) / b^i % b = convolution f g n i := by
  rw [← packed_product b n f g hs]
  exact digit_read (Nat.zero_le _ |>.trans_lt hb) _ _ _ hi
    (fun k => lt_of_le_of_lt (conv_bound hf hg k) hb)
end RensLocation
