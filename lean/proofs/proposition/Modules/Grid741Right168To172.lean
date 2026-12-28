import FastUpper

namespace RensLocation.Node741Right168

def data : List ℕ := [100000000000000000000, 6982325298798941184, 4121949419979927552, 2874918161875533312, 2168098166847229696, 1709119537081384960, 1385609125421007872, 1145060095001507328]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 8 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 8
  · have h : ∀ j : Fin 8, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 146465486829 8 71834842882694444445 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 146465486829 8 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (146465486829/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=146465486829) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right168

namespace RensLocation.Node741Right169

def data : List ℕ := [100000000000000000000, 6792092726417298432, 4012846582433944064, 2802033807481503744, 2116184381731233792, 1670998428153053440, 1357214508235502336, 1123800592081853952]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 8 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 8
  · have h : ∀ j : Fin 8, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 150533972573 8 71834842882694444445 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 150533972573 8 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (150533972573/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=150533972573) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right169

namespace RensLocation.Node741Right170

def data : List ℕ := [100000000000000000000, 6606511007244979200, 3906171669368160768, 2730536018033958912, 2065039962426217728, 1633246994266422272, 1328924693248630016, 1102472915125939968]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 8 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 8
  · have h : ∀ j : Fin 8, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 154715471810 8 71834842882694444445 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 154715471810 8 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (154715471810/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=154715471810) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right170

namespace RensLocation.Node741Right171

def data : List ℕ := [100000000000000000000, 6425509886304914432, 3801907031081960960, 2660433844819612160, 2014688936502688512, 1595896737713500928, 1300773423513062144, 1081109511030246528]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 8 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 8
  · have h : ∀ j : Fin 8, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 159013123804 8 71834842882694444445 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 159013123804 8 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (159013123804/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=159013123804) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right171

namespace RensLocation.Node741Right172

def data : List ℕ := [100000000000000000000, 6385263814464540672, 3778694127755901952, 2644797601034045952, 2003430981025266688, 1587521060505041408, 1294438941219551488, 1076283629240183168]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 8 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 8
  · have h : ∀ j : Fin 8, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 160000000000 8 71834842882694444445 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 160000000000 8 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (160000000000/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=160000000000) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right172
