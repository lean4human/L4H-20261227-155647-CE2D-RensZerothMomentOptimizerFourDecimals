import PackedKernel
import PackEval
namespace RensLocation

def productCode (b n : ℕ) (y q : ℕ → ℕ) :=
  nested b (mirrorVec y n) 0 (2*n) * nested b (mirrorKernel q n) 0 (6*n+1)

lemma kernel_bound {S T t : ℕ} (htt : T ≤ t) (k : ℕ) :
    intKernel S T t k ≤ S := by
  unfold intKernel
  split
  · exact Nat.zero_le _
  apply Nat.div_le_of_le_mul
  calc
    S*t*T ≤ S*t*t := Nat.mul_le_mul_left _ htt
    _ ≤ _ := by nlinarith [Nat.zero_le (S*(k*T)^2)]

lemma productCode_spec {b n S M : ℕ} (y q : ℕ → ℕ)
    (hy : ∀ j, y j ≤ M) (hq : ∀ j, q j ≤ S)
    (hb : 2*n*(M*S) < b) (i : ℕ) (hi : i < 2*n) :
    digitsAt b (productCode b n y q) (4*n+i) =
      sumN (fun j => (q (max i j-min i j) + q (i+j+1))*y j) n := by
  have h : ∀ j, mirrorVec y n j ≤ M := by
    intro j
    unfold mirrorVec
    split <;> apply hy
  have k : ∀ j, mirrorKernel q n j ≤ S := by
    intro j
    unfold mirrorKernel
    split
    · apply hq
    · exact Nat.zero_le _
  have supp : ∀ j, 6*n+1 ≤ j → mirrorKernel q n j = 0 := by
    intro j hj
    rw [mirrorKernel,ite_eq_right (by omega)]
  unfold digitsAt productCode
  simp only [nested_eq,Nat.zero_add]
  rw [read_product h k supp hb _ (by omega),extract_conv y q n i hi]

def codeRow (b z S T t n L : ℕ) (y : ℕ → ℕ) (i : ℕ) : ℤ :=
  (digitsAt b z (4*n+i) : ℤ) -
    ↑((2*sumN (fun j => intKernel S T t (j+1)) i + L*(2*i+1))*y i)

lemma codeRow_eq {b S T t n L M : ℕ} {y : ℕ → ℕ}
    (htt : T ≤ t) (hy : ∀ j, y j ≤ M) (hb : 2*n*(M*S) < b)
    (i : ℕ) (hi : i < 2*n) :
    codeRow b (productCode b n y (intKernel S T t)) S T t n L y i =
      fastRow S T t n L y i := by
  unfold codeRow fastRow
  rw [productCode_spec y _ hy (kernel_bound htt) hb i hi]
end RensLocation
