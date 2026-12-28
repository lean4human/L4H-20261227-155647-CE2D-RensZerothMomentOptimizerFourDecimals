import KernelRoundoff
import FloorKernel
namespace RensLocation
open Finset

noncomputable def kernelTable (S T t : ℕ) (j : ℕ) : ℝ :=
  (intKernel S T t j : ℝ)/S

noncomputable def errorBudget (S n : ℕ) (y : ℕ → ℝ) (M : ℝ) :=
  2*(1/(S:ℝ))*(∑ j ∈ range n, |y j|) + 2*(n:ℝ)*(1/(S:ℝ))*M

lemma tableBound {S T t n : ℕ} (hs : 0 < S) (ht : 0 < T) (hp : 0 < t)
    {M : ℝ} (hm : 0 ≤ M) (L : ℝ) (y : ℕ → ℝ)
    (bound : ∀ j, |y j| ≤ M) (hy : ∀ j, n ≤ j → y j = 0)
    (i : ℕ) (hi : i < 2*n) :
    |residue (range n) ((t:ℝ)/T) L y i - approxRow n (kernelTable S T t) L y i| ≤
      errorBudget S n y M := by
  exact residueError (by positivity) hm bound hy
    (by simp [intKernel]) (fun _ hj _ => floorKernel hs ht hp hj) i hi

theorem pointTest {S T t n : ℕ} (hs : 0 < S) (ht : 0 < T) (hp : 0 < t)
    {M L : ℝ} (hm : 0 ≤ M) (hL : 2/3 < L) (hn : 0 < n) (y : ℕ → ℝ)
    (bound : ∀ j, |y j| ≤ M) (hy : ∀ j, n ≤ j → y j = 0) (h0 : y 0 = 1)
    (cert : let r := approxRow n (kernelTable S T t) L y
            let δ := errorBudget S n y M
            (∑ i ∈ range n, y i * r i) + δ * (∑ i ∈ range n, |y i|) +
              ((∑ i ∈ (range (2*n)).erase 0, (|r i|+δ)^2 / w i) +
              25*((t:ℝ)/T)^2*(∑ j ∈ range n, |y j|)^2 / (8*((↑(2*n-1 : ℕ) : ℝ))^4)) /
              (L-2/3) ≤ 0) (N : ℕ) (x : ℕ → ℝ) :
    form (range N) ((t:ℝ)/T) L x ≤ 0 :=
  approximateTest (by positivity) hL hn y _ hy h0
    (tableBound hs ht hp hm L y bound hy) cert N x
end RensLocation
