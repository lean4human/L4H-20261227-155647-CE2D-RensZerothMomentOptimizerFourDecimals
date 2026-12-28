import KernelChord
namespace RensLocation

def intKernel (S T t j : ℕ) : ℕ :=
  if j = 0 then 0 else S*t*T / (t*t + (j*T)^2)

lemma floorKernel {S T t j : ℕ} (hs : 0 < S) (ht : 0 < T) (hp : 0 < t) (hj : 0 < j) :
    |k ((t:ℝ)/T) j - (intKernel S T t j : ℝ)/S| ≤ 1/(S:ℝ) := by
  let d := t*t+(j*T)^2
  let a := S*t*T
  have hd : 0 < d := by unfold d; positivity
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hs' : (0:ℝ) < S := by exact_mod_cast hs
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  have low : ((a/d : ℕ):ℝ) * d ≤ a := by exact_mod_cast Nat.div_mul_le_self a d
  have high : (a:ℝ) < (((a/d : ℕ):ℝ)+1) * d := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (a/d))
  have scale : k ((t:ℝ)/T) j * S = (a:ℝ)/d := by
    unfold k a d
    push_cast
    field_simp
  unfold intKernel
  rw [ite_eq_right (Nat.ne_of_gt hj),le_div_iff₀ hs']
  change |k ((t:ℝ)/T) j - ((a/d : ℕ):ℝ)/S| * S ≤ 1
  have mulabs (x : ℝ) : |x| * S = |x * S| := by rw [abs_mul,abs_of_pos hs']
  rw [mulabs,sub_mul,div_mul_cancel₀ _ hs'.ne',scale]
  exact abs_le.mpr ⟨by linarith only [(le_div_iff₀ hd').mpr low],
    by linarith only [(div_lt_iff₀ hd').mpr high]⟩
end RensLocation
