import PackedDigits
namespace RensLocation
open Finset

def encode (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => encode b f n + f n * b^n

lemma encode_eq (b : ℕ) (f : ℕ → ℕ) (n : ℕ) : encode b f n = packed b f n := by
  unfold packed
  induction n with
  | zero => simp [encode]
  | succ n ih => rw [encode,ih,sum_range_succ]

def nested (b : ℕ) (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f a + b * nested b f (a+1) n

lemma nested_eq (b : ℕ) (f : ℕ → ℕ) (a n : ℕ) :
    nested b f a n = packed b (fun j => f (a+j)) n := by
  induction n generalizing a with
  | zero => simp [nested,packed]
  | succ n ih =>
    rw [nested,ih,packed_cons]
    simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

def digitsAt (b x i : ℕ) := x / b^i % b
end RensLocation
