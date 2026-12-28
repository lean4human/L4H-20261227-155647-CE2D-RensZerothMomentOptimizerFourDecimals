import TailSeries
namespace RensLocation
open Finset

lemma tailBound {s : Finset ℕ} {v L : ℝ} {n : ℕ}
    (hv : 0 < v) (hn : 0 < n) (y : ℕ → ℝ) (hy : ∀ j, n ≤ j → y j = 0)
    (N : ℕ) :
    (∑ j ∈ range N, residue s v L y (2*n+j)^2 / w (2*n+j)) ≤
      25*v^2*(∑ j ∈ s, |y j|)^2 / (8*((↑(2*n-1 : ℕ) : ℝ))^4) := by
  let m := 2*n-1
  have hm : 0 < m := by unfold m; omega
  let C := 25*v^2*(∑ j ∈ s, |y j|)^2 / 8
  have hc : 0 ≤ C := by unfold C; positivity
  have b := mul_le_mul_of_nonneg_left
    ((tailSeries m N hm).trans (sub_le_self _ (by positivity))) hc
  rw [mul_sum] at b
  refine le_trans (sum_le_sum ?_) (b.trans_eq ?_)
  · intro j _
    let i := 2*n+j
    have hi : (0:ℝ) < i := by exact_mod_cast (show 0 < i by unfold i; omega)
    have eq : (m:ℝ)+j+1 = i := by
      exact_mod_cast (show m+j+1 = i by unfold m i; omega)
    rw [eq]
    have a := tailResidue (s:=s) (L:=L) (i:=i) hv hn (by unfold i; omega) y hy
    have h := pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs] at h
    have hw : 2*(i:ℝ) ≤ w i := by unfold w; linarith
    refine (div_le_div₀ (sq_nonneg _) h (by positivity : 0 < 2*(i:ℝ)) hw).trans_eq ?_
    unfold C
    field_simp
    ring
  · unfold C m
    ring
end RensLocation
