import IntegerLower
namespace RensLocation
open Finset

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f n

def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => sumZ f n + f n

lemma sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,sum_range_succ]

lemma sumZ_eq (f : ℕ → ℤ) (n : ℕ) : sumZ f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [sumZ,ih,sum_range_succ]

lemma offset_eq (f : ℕ → ℕ) (n : ℕ) : sumN (fun i => f (i+1)) n = ∑ i ∈ Icc 1 n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    have e : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    rw [sumN,ih,e,sum_insert (by simp),add_comm]

def fastRow (S T t n L : ℕ) (y : ℕ → ℕ) (i : ℕ) : ℤ :=
  let q := intKernel S T t
  (sumN (fun j => (q (max i j-min i j) + q (i+j+1))*y j) n : ℤ) -
    ↑((2*sumN (fun j => q (j+1)) i + L*(2*i+1))*y i)

lemma fastRow_eq (S T t n L : ℕ) (y : ℕ → ℕ) :
    fastRow S T t n L y = rowZ S T t n L y := by
  funext i
  unfold fastRow rowZ
  dsimp only
  rw [offset_eq,sumN_eq]

def fastDot (S T t n L : ℕ) (y : ℕ → ℕ) :=
  sumZ (fun i => (y i:ℤ)*fastRow S T t n L y i) n

def fastError (n M : ℕ) (y : ℕ → ℕ) := 2*sumN y n+2*n*M

theorem fastLower {S T t n M L : ℕ} (hs : 0 < S) (ht : 0 < T) (hp : 0 < t)
    (y : ℕ → ℕ) (bound : ∀ j, y j ≤ M) (hy : ∀ j, n ≤ j → y j = 0)
    (cert : (fastError n M y : ℤ)*↑(sumN y n) < fastDot S T t n L y) :
    0 < form (range n) ((t:ℝ)/T) ((L:ℝ)/S) (scaled S y) := by
  apply integerLower hs ht hp y bound hy
  unfold fastError fastDot at cert
  rw [sumN_eq,sumZ_eq,fastRow_eq] at cert
  exact cert
end RensLocation
