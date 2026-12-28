import FastUpper

namespace RensLocation.Node741Left24

def data : List ℕ := [100000000000000000000, 11320548086257147904]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 2410505472 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 2410505472 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (2410505472/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=2410505472) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left24

namespace RensLocation.Node741Left25

def data : List ℕ := [100000000000000000000, 11573920028743000064]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 2479377056 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 2479377056 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (2479377056/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=2479377056) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left25

namespace RensLocation.Node741Left26

def data : List ℕ := [100000000000000000000, 11830835546789605376]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 2550216400 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 2550216400 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (2550216400/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=2550216400) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left26

namespace RensLocation.Node741Left27

def data : List ℕ := [100000000000000000000, 12091220641520689152]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 2623079725 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 2623079725 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (2623079725/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=2623079725) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left27

namespace RensLocation.Node741Left28

def data : List ℕ := [100000000000000000000, 12354992886975449088]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 2698024859 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 2698024859 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (2698024859/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=2698024859) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left28

namespace RensLocation.Node741Left29

def data : List ℕ := [100000000000000000000, 12622061161659555840]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 2775111283 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 2775111283 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (2775111283/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=2775111283) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left29

namespace RensLocation.Node741Left30

def data : List ℕ := [100000000000000000000, 12892325387184840704]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 2854400176 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 2854400176 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (2854400176/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=2854400176) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left30

namespace RensLocation.Node741Left31

def data : List ℕ := [100000000000000000000, 13165676300772571136]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 2935954466 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 2935954466 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (2935954466/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=2935954466) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left31

namespace RensLocation.Node741Left32

def data : List ℕ := [100000000000000000000, 13441995236320516096]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 3019838879 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 3019838879 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (3019838879/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=3019838879) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left32

namespace RensLocation.Node741Left33

def data : List ℕ := [100000000000000000000, 13721153927823425536]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 3106119989 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 3106119989 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (3106119989/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=3106119989) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left33

namespace RensLocation.Node741Left34

def data : List ℕ := [100000000000000000000, 14003014353955737600]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 3194866274 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 3194866274 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (3194866274/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=3194866274) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left34

namespace RensLocation.Node741Left35

def data : List ℕ := [100000000000000000000, 14287428590924339200]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 3286148167 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 3286148167 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (3286148167/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=3286148167) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left35

namespace RensLocation.Node741Left36

def data : List ℕ := [100000000000000000000, 14574238715596376064]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 3380038114 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 3380038114 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (3380038114/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=3380038114) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left36

namespace RensLocation.Node741Left37

def data : List ℕ := [100000000000000000000, 14863276735875643392]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 3476610631 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 3476610631 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (3476610631/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=3476610631) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left37

namespace RensLocation.Node741Left38

def data : List ℕ := [100000000000000000000, 15154364561035505664]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 3575942363 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 3575942363 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (3575942363/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=3575942363) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left38

namespace RensLocation.Node741Left39

def data : List ℕ := [100000000000000000000, 15447314011861563392]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 3678112144 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 3678112144 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (3678112144/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=3678112144) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left39

namespace RensLocation.Node741Left40

def data : List ℕ := [100000000000000000000, 15741926884674555904]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 2 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 2
  · have h : ∀ j : Fin 2, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 3783201062 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 3783201062 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (3783201062/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=3783201062) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left40

namespace RensLocation.Node741Left41

def data : List ℕ := [100000000000000000000, 16037995045881042944, 4502952726652044288]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 3 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 3
  · have h : ∀ j : Fin 3, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 3891292520 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 3891292520 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (3891292520/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=3891292520) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left41

namespace RensLocation.Node741Left42

def data : List ℕ := [100000000000000000000, 16335300596207372288, 4626145501098285056]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 3 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 3
  · have h : ∀ j : Fin 3, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 4002472306 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 4002472306 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (4002472306/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=4002472306) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left42

namespace RensLocation.Node741Left43

def data : List ℕ := [100000000000000000000, 16633616064613105664, 4751658552636530688]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 3 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 3
  · have h : ∀ j : Fin 3, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 4116828657 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 4116828657 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (4116828657/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=4116828657) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left43

namespace RensLocation.Node741Left44

def data : List ℕ := [100000000000000000000, 16932704674598694912, 4879454337059087360]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 3 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 3
  · have h : ∀ j : Fin 3, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 4234452332 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 4234452332 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (4234452332/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=4234452332) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left44

namespace RensLocation.Node741Left45

def data : List ℕ := [100000000000000000000, 17232320656241342464, 5009489112935628800]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 3 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 3
  · have h : ∀ j : Fin 3, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 4355436684 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 4355436684 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (4355436684/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=4355436684) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left45

namespace RensLocation.Node741Left46

def data : List ℕ := [100000000000000000000, 17532209608162787328, 5141712791726031872]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 3 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 3
  · have h : ∀ j : Fin 3, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 4479877732 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 4479877732 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (4479877732/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=4479877732) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left46

namespace RensLocation.Node741Left47

def data : List ℕ := [100000000000000000000, 17832108921781305344, 5276068817119624192]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 3 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 3
  · have h : ∀ j : Fin 3, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 4607874238 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 4607874238 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (4607874238/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=4607874238) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left47
