import FastUpper

namespace RensLocation.Node741Left48

def data : List ℕ := [100000000000000000000, 18131748261156087808, 5412494073404662784]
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
    (fastDot 100000000000000000000 10000000000 4739527787 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 4739527787 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (4739527787/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=4739527787) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left48

namespace RensLocation.Node741Left49

def data : List ℕ := [100000000000000000000, 18430850087741396992, 5550918820580925440]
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
    (fastDot 100000000000000000000 10000000000 4874942866 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 4874942866 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (4874942866/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=4874942866) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left49

namespace RensLocation.Node741Left50

def data : List ℕ := [100000000000000000000, 18729130239672651776, 5691266663028886528]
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
    (fastDot 100000000000000000000 10000000000 5014226947 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 5014226947 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (5014226947/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=5014226947) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left50

namespace RensLocation.Node741Left51

def data : List ℕ := [100000000000000000000, 19026298561524367360, 5833454552700861440]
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
    (fastDot 100000000000000000000 10000000000 5157490574 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 5157490574 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (5157490574/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=5157490574) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left51

namespace RensLocation.Node741Left52

def data : List ℕ := [100000000000000000000, 19322059565776343040, 5977392820519672832]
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
    (fastDot 100000000000000000000 10000000000 5304847447 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 5304847447 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (5304847447/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=5304847447) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left52

namespace RensLocation.Node741Left53

def data : List ℕ := [100000000000000000000, 19616113148232089600, 6122985249107846144]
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
    (fastDot 100000000000000000000 10000000000 5456414516 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 5456414516 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (5456414516/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=5456414516) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left53

namespace RensLocation.Node741Left54

def data : List ℕ := [100000000000000000000, 19908155325797994496, 6270129174359731200]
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
    (fastDot 100000000000000000000 10000000000 5612312073 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 5612312073 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (5612312073/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=5612312073) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left54

namespace RensLocation.Node741Left55

def data : List ℕ := [100000000000000000000, 20197878998936023040, 6418715619004880896]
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
    (fastDot 100000000000000000000 10000000000 5772663846 3 71834842882694444445 coeff +
      (fastError 3 100000000000000000000 coeff : ℤ)*↑(sumN coeff 3)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 5772663846 3 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (5772663846/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=5772663846) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 3) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left55

namespace RensLocation.Node741Left56

def data : List ℕ := [100000000000000000000, 20484974736458964992, 6568629459311304704, 2677122998102364672]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 4 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 4
  · have h : ∀ j : Fin 4, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 5937597098 4 71834842882694444445 coeff +
      (fastError 4 100000000000000000000 coeff : ℤ)*↑(sumN coeff 4)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 5937597098 4 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (5937597098/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=5937597098) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 4) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left56

namespace RensLocation.Node741Left57

def data : List ℕ := [100000000000000000000, 20769131569773436928, 6719749620594893824, 2752899619902069760]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 4 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 4
  · have h : ∀ j : Fin 4, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 6107242729 4 71834842882694444445 coeff +
      (fastError 4 100000000000000000000 coeff : ℤ)*↑(sumN coeff 4)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 6107242729 4 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (6107242729/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=6107242729) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 4) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left57

namespace RensLocation.Node741Left58

def data : List ℕ := [100000000000000000000, 21050037782521643008, 6871949296001644544, 2830039002844769792]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 4 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 4
  · have h : ∀ j : Fin 4, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 6281735378 4 71834842882694444445 coeff +
      (fastError 4 100000000000000000000 coeff : ℤ)*↑(sumN coeff 4)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 6281735378 4 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (6281735378/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=6281735378) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 4) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left58

namespace RensLocation.Node741Left59

def data : List ℕ := [100000000000000000000, 21327381696212160512, 7025096190489831424, 2908507822400373248]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 4 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 4
  · have h : ∀ j : Fin 4, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 6461213531 4 71834842882694444445 coeff +
      (fastError 4 100000000000000000000 coeff : ℤ)*↑(sumN coeff 4)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 6461213531 4 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (6461213531/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=6461213531) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 4) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left59

namespace RensLocation.Node741Left60

def data : List ℕ := [100000000000000000000, 21600852434488807424, 7179052782277983232, 2988268905925534208]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 4 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 4
  · have h : ∀ j : Fin 4, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 6645819631 4 71834842882694444445 coeff +
      (fastError 4 100000000000000000000 coeff : ℤ)*↑(sumN coeff 4)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 6645819631 4 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (6645819631/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=6645819631) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 4) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left60

namespace RensLocation.Node741Left61

def data : List ℕ := [100000000000000000000, 21870140657482100736, 7333676598162532352, 3069281207682824704]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 4 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 4
  · have h : ∀ j : Fin 4, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 6835700191 4 71834842882694444445 coeff +
      (fastError 4 100000000000000000000 coeff : ℤ)*↑(sumN coeff 4)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 6835700191 4 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (6835700191/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=6835700191) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 4) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left61

namespace RensLocation.Node741Left62

def data : List ℕ := [100000000000000000000, 22134939255927083008, 7488820497843610624, 3151499794696464896]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 4 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 4
  · have h : ∀ j : Fin 4, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 7031005910 4 71834842882694444445 coeff +
      (fastError 4 100000000000000000000 coeff : ℤ)*↑(sumN coeff 4)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 7031005910 4 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (7031005910/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=7031005910) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 4) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left62

namespace RensLocation.Node741Left63

def data : List ℕ := [100000000000000000000, 22394943996262703104, 7644332962904719360, 3234875842754405888]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 4 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 4
  · have h : ∀ j : Fin 4, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 7231891793 4 71834842882694444445 coeff +
      (fastError 4 100000000000000000000 coeff : ℤ)*↑(sumN coeff 4)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 7231891793 4 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (7231891793/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=7231891793) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 4) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left63

namespace RensLocation.Node741Left64

def data : List ℕ := [100000000000000000000, 22649854103189192704, 7800058382859046912, 3319356640006288384, 1645337787602676736]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 5 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 5
  · have h : ∀ j : Fin 5, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 7438517272 5 71834842882694444445 coeff +
      (fastError 5 100000000000000000000 coeff : ℤ)*↑(sumN coeff 5)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 7438517272 5 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (7438517272/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=7438517272) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 5) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left64

namespace RensLocation.Node741Left65

def data : List ℕ := [100000000000000000000, 22899372781018746880, 7955837339164553216, 3404885599995108352, 1693435547793058816]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 5 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 5
  · have h : ∀ j : Fin 5, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 7651046336 5 71834842882694444445 coeff +
      (fastError 5 100000000000000000000 coeff : ℤ)*↑(sumN coeff 5)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 7651046336 5 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (7651046336/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=7651046336) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 5) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left65

namespace RensLocation.Node741Left66

def data : List ℕ := [100000000000000000000, 23143207651872681984, 8111506873688094720, 3491402278002756096, 1742457487894154752]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 5 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 5
  · have h : ∀ j : Fin 5, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 7869647659 5 71834842882694444445 coeff +
      (fastError 5 100000000000000000000 coeff : ℤ)*↑(sumN coeff 5)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 7869647659 5 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (7869647659/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=7869647659) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 5) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left66

namespace RensLocation.Node741Left67

def data : List ℕ := [100000000000000000000, 23381071114908549120, 8266900743227548672, 3578842392436177920, 1792385606390521856]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 5 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 5
  · have h : ∀ j : Fin 5, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 8094494734 5 71834842882694444445 coeff +
      (fastError 5 100000000000000000000 coeff : ℤ)*↑(sumN coeff 5)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 8094494734 5 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (8094494734/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=8094494734) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 5) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left67

namespace RensLocation.Node741Left68

def data : List ℕ := [100000000000000000000, 23612680619993673728, 8421849655032881152, 3667137849202437632, 1843199407823689984]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 5 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 5
  · have h : ∀ j : Fin 5, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 8325766012 5 71834842882694444445 coeff +
      (fastError 5 100000000000000000000 coeff : ℤ)*↑(sumN coeff 5)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 8325766012 5 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (8325766012/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=8325766012) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 5) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left68

namespace RensLocation.Node741Left69

def data : List ℕ := [100000000000000000000, 23837758847111712768, 8576181475964270592, 3756216765304606208, 1894875839343520768, 1063875615395500288]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 6 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 6
  · have h : ∀ j : Fin 6, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 8563645040 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 8563645040 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (8563645040/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=8563645040) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left69

namespace RensLocation.Node741Left70

def data : List ℕ := [100000000000000000000, 24050814848157569024, 8726002864240491520, 3843814897565005824, 1946104034949754880, 1095052804584559232]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 6 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 6
  · have h : ∀ j : Fin 6, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 8802295666 6 71867717387129912745 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71867717387129912745:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 8802295666 6 100000000000000000000 71867717387129912745 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (8802295666/10000000000) (71867717387129912745/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=8802295666) (L:=71867717387129912745) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left70

namespace RensLocation.Node741Left71

def data : List ℕ := [100000000000000000000, 24242747045545230336, 8864384499287164928, 3925743089431112704, 1994392017724544000, 1124590088193391488]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 6 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 6
  · have h : ∀ j : Fin 6, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 9029985842 6 71957075333162345361 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71957075333162345361:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 9029985842 6 100000000000000000000 71957075333162345361 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (9029985842/10000000000) (71957075333162345361/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=9029985842) (L:=71957075333162345361) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left71
