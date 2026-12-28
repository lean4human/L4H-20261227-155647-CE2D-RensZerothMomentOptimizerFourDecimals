import Continuity
namespace RensLocation
open Finset

lemma formMul (s : Finset ℕ) (v P a : ℝ) (x : ℕ → ℝ) :
    form s v P (fun i => x i*a) = form s v P x * a^2 := by
  unfold form
  rw [sub_mul, sum_mul, sum_mul]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun i _ => by ring

theorem lowScore {n : ℕ} {v P : ℝ} {x : ℕ → ℝ} (hn : 0 < n)
    (hv : 0 < v) (hx : x 0 ≠ 0) (h : 0 < form (range n) v P x) :
    P < score v := by
  let b := ∑ i ∈ range n, w i * (x i)^2
  have hb : 0 < b := by
    refine sum_pos' (fun i _ => by unfold w; positivity) ⟨0,mem_range.mpr hn,?_⟩
    simpa [w] using sq_pos_of_ne_zero hx
  let a := (Real.sqrt b)⁻¹
  have ha : a^2 = b⁻¹ := by unfold a; rw [inv_pow,Real.sq_sqrt hb.le]
  let y := fun i : Fin n => x i.val * a
  have hy : rensNormSquared y = 1 := by
    rw [← normRange (z:=fun i => x i*a) (fun _ => rfl)]
    simp_rw [mul_pow, ← mul_assoc]
    rw [← sum_mul,ha]
    exact mul_inv_cancel₀ hb.ne'
  have e := bridge v P y (fun i => x i*a) (fun _ => rfl)
  rw [hy,mul_one,formMul,ha] at e
  unfold score
  rw [lt_div_iff₀ hv]
  refine lt_of_lt_of_le ?_ (le_csSup (scoresBound hv) ⟨n,y,hy,rfl⟩)
  rw [← sub_pos,e]
  exact mul_pos hv (mul_pos h (inv_pos.mpr hb))
end RensLocation
