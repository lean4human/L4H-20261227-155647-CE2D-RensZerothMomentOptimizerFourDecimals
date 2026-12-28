import PackEval
namespace RensLocation

def listCode (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + b * listCode b xs

lemma listDigit {b : ℕ} (hb : 0 < b) (l : List ℕ) (hl : ∀ x ∈ l, x < b) (i : ℕ) :
    digitsAt b (listCode b l) i = l[i]?.getD 0 := by
  unfold digitsAt
  induction l generalizing i with
  | nil => simp [listCode]
  | cons x xs ih =>
    have hx := hl x (by simp)
    have hxs : ∀ y ∈ xs, y < b := fun y hy => hl y (by simp [hy])
    cases i with
    | zero =>
      rw [listCode,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
      rfl
    | succ i =>
      rw [listCode,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt hx,zero_add,ih hxs i]
      rfl

lemma listDigit_max {b M : ℕ} (h : M < b) (l : List ℕ) (hl : ∀ x ∈ l, x ≤ M) (i : ℕ) :
    digitsAt b (listCode b l) i ≤ M := by
  rw [listDigit (Nat.zero_le _ |>.trans_lt h) l (fun x hx => lt_of_le_of_lt (hl x hx) h)]
  by_cases hi : i < l.length
  · simpa [List.getElem?_eq_getElem hi] using hl l[i] (List.getElem_mem hi)
  simp [List.getElem?_eq_none (Nat.le_of_not_gt hi)]

lemma listDigit_zero {b M : ℕ} (h : M < b) (l : List ℕ) (hl : ∀ x ∈ l, x ≤ M) (i : ℕ)
    (hi : l.length ≤ i) : digitsAt b (listCode b l) i = 0 := by
  rw [listDigit (Nat.zero_le _ |>.trans_lt h) l (fun x hx => lt_of_le_of_lt (hl x hx) h)]
  simp [List.getElem?_eq_none hi]
end RensLocation
