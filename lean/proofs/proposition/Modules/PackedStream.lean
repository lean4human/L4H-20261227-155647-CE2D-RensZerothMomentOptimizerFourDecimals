import PrefixEval
namespace RensLocation
open Finset

def stream (b : ℕ) (z : ℕ) (f : ℕ → ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f a (z%b) + stream b (z/b) f (a+1) n

lemma stream_eq (b z : ℕ) (f : ℕ → ℕ → ℕ) (a n : ℕ) :
    stream b z f a n = ∑ i ∈ range n, f (a+i) (digitsAt b z i) := by
  induction n generalizing a z with
  | zero => simp [stream]
  | succ n ih =>
    rw [stream,ih,sum_range_succ',add_comm]
    simp only [digitsAt,pow_zero,Nat.div_one,Nat.add_zero,pow_succ',Nat.div_div_eq_div_mul,
      Nat.add_assoc,Nat.add_comm 1]

def runningSum (q : ℕ → ℕ) (n : ℕ) := sumN (fun i => q (i+1)) n

def rolling (b : ℕ) (q : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (a z p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f a (z%b) p + rolling b q f (a+1) (z/b) (p+q (a+1)) n

lemma rolling_eq (b : ℕ) (q : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℕ)
    (a z n : ℕ) :
    rolling b q f a z (runningSum q a) n =
      ∑ i ∈ range n, f (a+i) (digitsAt b z i) (runningSum q (a+i)) := by
  induction n generalizing a z with
  | zero => simp [rolling]
  | succ n ih =>
    have r : runningSum q a + q (a+1) = runningSum q (a+1) := by rw [runningSum,runningSum,sumN]
    rw [rolling,r,ih,sum_range_succ',add_comm]
    simp only [digitsAt,pow_zero,Nat.div_one,Nat.add_zero,pow_succ',Nat.div_div_eq_div_mul,
      Nat.add_assoc,Nat.add_comm 1]
end RensLocation
