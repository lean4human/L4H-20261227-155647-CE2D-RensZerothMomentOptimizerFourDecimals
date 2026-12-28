import FastUpper

namespace RensLocation.Node741Left0

def data : List ℕ := [100000000000000000000, 6488150970382823424]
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
    (fastDot 100000000000000000000 10000000000 1250000000 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1250000000 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1250000000/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1250000000) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left0

namespace RensLocation.Node741Left1

def data : List ℕ := [100000000000000000000, 6539181108675144704]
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
    (fastDot 100000000000000000000 10000000000 1261001570 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1261001570 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1261001570/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1261001570) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left1

namespace RensLocation.Node741Left2

def data : List ℕ := [100000000000000000000, 6705573670909921280]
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
    (fastDot 100000000000000000000 10000000000 1297030186 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1297030186 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1297030186/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1297030186) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left2

namespace RensLocation.Node741Left3

def data : List ℕ := [100000000000000000000, 6875565504858576896]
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
    (fastDot 100000000000000000000 10000000000 1334088191 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1334088191 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1334088191/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1334088191) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left3

namespace RensLocation.Node741Left4

def data : List ℕ := [100000000000000000000, 7049196186831455232]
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
    (fastDot 100000000000000000000 10000000000 1372204996 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1372204996 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1372204996/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1372204996) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left4

namespace RensLocation.Node741Left5

def data : List ℕ := [100000000000000000000, 7226503181420084224]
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
    (fastDot 100000000000000000000 10000000000 1411410852 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1411410852 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1411410852/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1411410852) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left5

namespace RensLocation.Node741Left6

def data : List ℕ := [100000000000000000000, 7407521648919093248]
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
    (fastDot 100000000000000000000 10000000000 1451736876 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1451736876 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1451736876/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1451736876) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left6

namespace RensLocation.Node741Left7

def data : List ℕ := [100000000000000000000, 7592284217933256704]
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
    (fastDot 100000000000000000000 10000000000 1493215072 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1493215072 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1493215072/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1493215072) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left7

namespace RensLocation.Node741Left8

def data : List ℕ := [100000000000000000000, 7780820777283914752]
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
    (fastDot 100000000000000000000 10000000000 1535878359 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1535878359 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1535878359/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1535878359) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left8

namespace RensLocation.Node741Left9

def data : List ℕ := [100000000000000000000, 7973158246315148288]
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
    (fastDot 100000000000000000000 10000000000 1579760597 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1579760597 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1579760597/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1579760597) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left9

namespace RensLocation.Node741Left10

def data : List ℕ := [100000000000000000000, 8169320337260752896]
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
    (fastDot 100000000000000000000 10000000000 1624896614 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1624896614 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1624896614/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1624896614) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left10

namespace RensLocation.Node741Left11

def data : List ℕ := [100000000000000000000, 8369327296792781824]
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
    (fastDot 100000000000000000000 10000000000 1671322231 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1671322231 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1671322231/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1671322231) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left11

namespace RensLocation.Node741Left12

def data : List ℕ := [100000000000000000000, 8573195665882427392]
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
    (fastDot 100000000000000000000 10000000000 1719074294 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1719074294 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1719074294/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1719074294) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left12

namespace RensLocation.Node741Left13

def data : List ℕ := [100000000000000000000, 8780938010170586112]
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
    (fastDot 100000000000000000000 10000000000 1768190702 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1768190702 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1768190702/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1768190702) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left13

namespace RensLocation.Node741Left14

def data : List ℕ := [100000000000000000000, 8992562643284654080]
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
    (fastDot 100000000000000000000 10000000000 1818710436 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1818710436 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1818710436/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1818710436) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left14

namespace RensLocation.Node741Left15

def data : List ℕ := [100000000000000000000, 9208073351697927168]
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
    (fastDot 100000000000000000000 10000000000 1870673591 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1870673591 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1870673591/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1870673591) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left15

namespace RensLocation.Node741Left16

def data : List ℕ := [100000000000000000000, 9427469104630378496]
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
    (fastDot 100000000000000000000 10000000000 1924121407 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1924121407 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1924121407/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1924121407) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left16

namespace RensLocation.Node741Left17

def data : List ℕ := [100000000000000000000, 9650743770331107328]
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
    (fastDot 100000000000000000000 10000000000 1979096304 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 1979096304 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (1979096304/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=1979096304) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left17

namespace RensLocation.Node741Left18

def data : List ℕ := [100000000000000000000, 9877885802492090368]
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
    (fastDot 100000000000000000000 10000000000 2035641912 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 2035641912 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (2035641912/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=2035641912) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left18

namespace RensLocation.Node741Left19

def data : List ℕ := [100000000000000000000, 10108877950799847424]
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
    (fastDot 100000000000000000000 10000000000 2093803109 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 2093803109 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (2093803109/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=2093803109) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left19

namespace RensLocation.Node741Left20

def data : List ℕ := [100000000000000000000, 10343696943586914304]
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
    (fastDot 100000000000000000000 10000000000 2153626054 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 2153626054 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (2153626054/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=2153626054) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left20

namespace RensLocation.Node741Left21

def data : List ℕ := [100000000000000000000, 10582313187973558272]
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
    (fastDot 100000000000000000000 10000000000 2215158226 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 2215158226 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (2215158226/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=2215158226) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left21

namespace RensLocation.Node741Left22

def data : List ℕ := [100000000000000000000, 10824690452806457344]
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
    (fastDot 100000000000000000000 10000000000 2278448460 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 2278448460 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (2278448460/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=2278448460) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left22

namespace RensLocation.Node741Left23

def data : List ℕ := [100000000000000000000, 11070785563384778752]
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
    (fastDot 100000000000000000000 10000000000 2343546987 2 71834842882694444445 coeff +
      (fastError 2 100000000000000000000 coeff : ℤ)*↑(sumN coeff 2)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 2343546987 2 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (2343546987/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=2343546987) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 2) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left23
