import FastUpper

namespace RensLocation.Node741Right96

def data : List ℕ := [100000000000000000000, 26294400113747652608, 12013877111433338880, 6335115327048411136, 3652755253916082688, 2252698626412673280, 1466203506533054464]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 7 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 7
  · have h : ∀ j : Fin 7, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 20370009064 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 20370009064 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (20370009064/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=20370009064) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right96

namespace RensLocation.Node741Right97

def data : List ℕ := [100000000000000000000, 26197627205436518400, 12048370103172657152, 6390194040212779008, 3701509998906834432, 2290946491165255424, 1495208517230318080]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 7 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 7
  · have h : ∀ j : Fin 7, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 20935842649 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 20935842649 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (20935842649/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=20935842649) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right97

namespace RensLocation.Node741Right98

def data : List ℕ := [100000000000000000000, 26088920684506443776, 12076491938204719104, 6442209642770570240, 3748894069956776448, 2328645374483019776, 1524052989997357568]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 7 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 7
  · have h : ∀ j : Fin 7, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 21517393833 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 21517393833 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (21517393833/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=21517393833) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right98

namespace RensLocation.Node741Right99

def data : List ℕ := [100000000000000000000, 25968310583353520128, 12098135343007879168, 6491041948682161152, 3794814117433111040, 2365729917743638016, 1552693127682574592]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 7 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 7
  · have h : ∀ j : Fin 7, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 22115099217 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 22115099217 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (22115099217/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=22115099217) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right99

namespace RensLocation.Node741Right100

def data : List ℕ := [100000000000000000000, 25835853011856203776, 12113205269652176896, 6536575064973339648, 3839177713092076032, 2402134331734071296, 1581084243021536256]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 7 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 7
  · have h : ∀ j : Fin 7, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 22729407528 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 22729407528 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (22729407528/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=22729407528) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right100

namespace RensLocation.Node741Right101

def data : List ℕ := [100000000000000000000, 25691631122171097088, 12121619713260515328, 6578697944210314240, 3881893688060275712, 2437792608950211584, 1609180887140808448]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 7 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 7
  · have h : ∀ j : Fin 7, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 23360779959 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 23360779959 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (23360779959/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=23360779959) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right101

namespace RensLocation.Node741Right102

def data : List ℕ := [100000000000000000000, 25535755878160543744, 12123310483671818240, 6617304935021678592, 3922872473617223168, 2472638740692542464, 1636936983990158336]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 7 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 7
  · have h : ∀ j : Fin 7, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 24009690513 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 24009690513 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (24009690513/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=24009690513) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right102

namespace RensLocation.Node741Right103

def data : List ℕ := [100000000000000000000, 25368366611147079680, 12118223922606397440, 6652296327833242624, 3962026443684726784, 2506606938079458816, 1664305970145054464]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 7 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 7
  · have h : ∀ j : Fin 7, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 24676626360 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 24676626360 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (24676626360/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=24676626360) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right103

namespace RensLocation.Node741Right104

def data : List ℕ := [100000000000000000000, 25189631349929992192, 12106321557433868288, 6683578891850668032, 3999270257028344320, 2539631855329505280, 1691240938764735744]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 7 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 7
  · have h : ∀ j : Fin 7, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 25362088203 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 25362088203 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (25362088203/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=25362088203) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right104

namespace RensLocation.Node741Right105

def data : List ℕ := [100000000000000000000, 24999746916080246784, 12087580683206412288, 6711066399620106240, 4034521197620421120, 2571648813993893376, 1717694786680451584]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 7 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 7
  · have h : ∀ j : Fin 7, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 26066590653 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 26066590653 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (26066590653/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=26066590653) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right105

namespace RensLocation.Node741Right106

def data : List ℕ := [100000000000000000000, 24798938778870042624, 12061994864971100160, 6734680135467810816, 4067699511811314688, 2602594026993306112, 1743620363666431488]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 7 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 7
  · have h : ∀ j : Fin 7, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 26790662615 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 26790662615 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (26790662615/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=26790662615) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right106

namespace RensLocation.Node741Right107

def data : List ℕ := [100000000000000000000, 24587460668004069376, 12029574352771850240, 6754349383926629376, 4098728740991947776, 2632404821381108736, 1768970622947084032]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 7 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 7
  · have h : ∀ j : Fin 7, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 27534847687 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 27534847687 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (27534847687/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=27534847687) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right107

namespace RensLocation.Node741Right108

def data : List ℕ := [100000000000000000000, 24365593948170039296, 11990346402673197056, 6770011893955313664, 4127536048208862208, 2661019858589614080, 1793698771795473152]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 7 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 7
  · have h : ∀ j : Fin 7, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 28299704567 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 28299704567 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (28299704567/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=28299704567) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right108

namespace RensLocation.Node741Right109

def data : List ℕ := [100000000000000000000, 24133646761008898048, 11944355497718153216, 6781614315010478080, 4154052537678346752, 2688379351431178752]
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
    (fastDot 100000000000000000000 10000000000 29085807471 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 29085807471 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (29085807471/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=29085807471) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right109

namespace RensLocation.Node741Right110

def data : List ℕ := [100000000000000000000, 23891952942833475584, 11891663463282552832, 6789112600832343040, 4178213566145345024, 2714425277270602240]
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
    (fastDot 100000000000000000000 10000000000 29893746567 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 29893746567 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (29893746567/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=29893746567) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right110

namespace RensLocation.Node741Right111

def data : List ℕ := [100000000000000000000, 23640870733763690496, 11832349473093955584, 6792472376542462976, 4199959044555105280, 2739101586432915968]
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
    (fastDot 100000000000000000000 10000000000 30724128416 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 30724128416 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (30724128416/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=30724128416) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right111

namespace RensLocation.Node741Right112

def data : List ℕ := [100000000000000000000, 23380781292165259264, 11766509942486370304, 6791669264985310208, 4219233729085820416, 2762354405648875520]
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
    (fastDot 100000000000000000000 10000000000 31577576427 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 31577576427 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (31577576427/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=31577576427) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right112

namespace RensLocation.Node741Right113

def data : List ℕ := [100000000000000000000, 23112087032418385920, 11694258306859841536, 6786689168060971008, 4235987500222807552, 2784132236183358464]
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
    (fastDot 100000000000000000000 10000000000 32454731327 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 32454731327 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (32454731327/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=32454731327) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right113

namespace RensLocation.Node741Right114

def data : List ℕ := [100000000000000000000, 22835209807988756480, 11615724685168844800, 6777528498973121536, 4250175628362663936, 2804386146252751360]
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
    (fastDot 100000000000000000000 10000000000 33356251641 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 33356251641 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (33356251641/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=33356251641) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right114

namespace RensLocation.Node741Right115

def data : List ℕ := [100000000000000000000, 22550588960678285312, 11531055429023438848, 6764194361551899648, 4261759024556278784, 2823069957681719296]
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
    (fastDot 100000000000000000000 10000000000 34282814186 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 34282814186 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (34282814186/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=34282814186) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right115

namespace RensLocation.Node741Right116

def data : List ℕ := [100000000000000000000, 22258679259315068928, 11440412559677677568, 6746704673034693632, 4270704474727098880, 2840140426652889088]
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
    (fastDot 100000000000000000000 10000000000 35235114579 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 35235114579 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (35235114579/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=35235114579) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right116

namespace RensLocation.Node741Right117

def data : List ℕ := [100000000000000000000, 21959948751293218816, 11343973096465545216, 6725088227021820928, 4276984855569193472, 2855557418443593216]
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
    (fastDot 100000000000000000000 10000000000 36213867761 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 36213867761 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (36213867761/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=36213867761) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right117

namespace RensLocation.Node741Right118

def data : List ℕ := [100000000000000000000, 21654876552843370496, 11241928282388774912, 6699384693932995584, 4280579330126392320, 2869284075894564864]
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
    (fastDot 100000000000000000000 10000000000 37219808532 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 37219808532 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (37219808532/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=37219808532) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right118

namespace RensLocation.Node741Right119

def data : List ℕ := [100000000000000000000, 21343950600740069376, 11134482713040551936, 6669644556686357504, 4281473521028983296, 2881286981478412288]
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
    (fastDot 100000000000000000000 10000000000 38253692102 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 38253692102 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (38253692102/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=38253692102) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right119
