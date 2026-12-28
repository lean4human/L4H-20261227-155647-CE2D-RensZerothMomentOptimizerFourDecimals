import FastUpper
namespace RensLocation
open Finset

def packed (b : ℕ) (f : ℕ → ℕ) (n : ℕ) := ∑ k ∈ range n, f k * b^k

lemma packed_cons (b : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    packed b f (n+1) = f 0 + b * packed b (fun k => f (k+1)) n := by
  unfold packed
  rw [sum_range_succ',add_comm,mul_sum,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

lemma digit_read {b : ℕ} (hb : 0 < b) (f : ℕ → ℕ) (n i : ℕ)
    (hi : i < n) (hf : ∀ k, f k < b) :
    packed b f n / b^i % b = f i := by
  induction i generalizing f n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [packed_cons,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0)]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [packed_cons,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt (hf 0),zero_add]
      exact ih (fun k => f (k+1)) n (by omega) (fun k => hf (k+1))

def slide (f : ℕ → ℕ) (a k : ℕ) : ℕ := if a ≤ k then f (k-a) else 0

lemma packed_slide (b : ℕ) (f : ℕ → ℕ) (a m : ℕ) :
    packed b (slide f a) (a+m) = b^a * packed b f m := by
  induction a with
  | zero => simp [show slide f 0 = f by funext k; simp [slide]]
  | succ a ih =>
    have e : (fun k => slide f (a+1) (k+1)) = slide f a := by
      funext k
      simp [slide]
    rw [Nat.succ_add,packed_cons,e,ih,pow_succ',mul_assoc]
    simp [slide]

lemma packed_shift {f : ℕ → ℕ} {m n a : ℕ} (b : ℕ)
    (hf : ∀ k, m ≤ k → f k = 0) (hn : a+m ≤ n) :
    packed b (slide f a) n = b^a * packed b f m := by
  rw [← packed_slide]
  unfold packed
  symm
  apply sum_subset (range_mono hn)
  intro k _ hk
  have ha : a+m ≤ k := Nat.le_of_not_lt (fun h => hk (mem_range.mpr h))
  rw [slide,ite_eq_left (by omega),hf _ (by omega),zero_mul]
end RensLocation
