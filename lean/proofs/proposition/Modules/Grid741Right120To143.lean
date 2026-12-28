import FastUpper

namespace RensLocation.Node741Right120

def data : List ℕ := [100000000000000000000, 21027665388632371200, 11021853376587706368, 6635928979931953152, 4279659659150580736, 2891536312621231616]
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
    (fastDot 100000000000000000000 10000000000 39316294660 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 39316294660 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (39316294660/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=39316294660) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right120

namespace RensLocation.Node741Right121

def data : List ℕ := [100000000000000000000, 20706519712467492864, 10904268614499244032, 6598309612115279872, 4275136705378026496, 2900005989717253120]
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
    (fastDot 100000000000000000000 10000000000 40408413956 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 40408413956 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (40408413956/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=40408413956) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right121

namespace RensLocation.Node741Right122

def data : List ℕ := [100000000000000000000, 20381014445880811520, 10781967012975493120, 6556868320248034304, 4267910443201496064, 2906673816227962880]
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
    (fastDot 100000000000000000000 10000000000 41530869899 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 41530869899 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (41530869899/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=41530869899) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right122

namespace RensLocation.Node741Right123

def data : List ℕ := [100000000000000000000, 20051650365351882752, 10655196235988983808, 6511696858078247936, 4257993539814727168, 2911521610021349888]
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
    (fastDot 100000000000000000000 10000000000 42684505173 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 42684505173 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (42684505173/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=42684505173) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right123

namespace RensLocation.Node741Right124

def data : List ℕ := [100000000000000000000, 19718926043620052992, 10524211811648491520, 6462896469239655424, 4245405573496010240, 2914535324882653696]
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
    (fastDot 100000000000000000000 10000000000 43870185872 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 43870185872 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (43870185872/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=43870185872) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right124

namespace RensLocation.Node741Right125

def data : List ℕ := [100000000000000000000, 19383335830515773440, 10389275885091184640, 6410577428237973504, 4230173025326543872, 2915705160920932352]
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
    (fastDot 100000000000000000000 10000000000 45088802146 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 45088802146 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (45088802146/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=45088802146) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right125

namespace RensLocation.Node741Right126

def data : List ℕ := [100000000000000000000, 19045367932151525376, 10250655948940670976, 6354858522120125440, 4212329233337093632, 2915025662482192384]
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
    (fastDot 100000000000000000000 10000000000 46341268872 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 46341268872 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (46341268872/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=46341268872) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right126

namespace RensLocation.Node741Right127

def data : List ℕ := [100000000000000000000, 18705502604212457472, 10108623565047412736, 6295866477454321664, 4191914307702031872, 2912495801913849344]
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
    (fastDot 100000000000000000000 10000000000 47628526340 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 47628526340 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (47628526340/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=47628526340) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right127

namespace RensLocation.Node741Right128

def data : List ℕ := [100000000000000000000, 18364210468442208256, 9963453089296160768, 6233735337407691776, 4168975005853409792, 2908119047459630592]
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
    (fastDot 100000000000000000000 10000000000 48951540960 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 48951540960 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (48951540960/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=48951540960) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right128

namespace RensLocation.Node741Right129

def data : List ℕ := [100000000000000000000, 18021950962026303488, 9815420411963275264, 6168605794837388288, 4143564566965783040, 2901903413466421248]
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
    (fastDot 100000000000000000000 10000000000 50311305986 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 50311305986 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (50311305986/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=50311305986) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right129

namespace RensLocation.Node741Right130

def data : List ℕ := [100000000000000000000, 17679170924881260544, 9664801724444416000, 6100624487489533952, 4115742505635665408, 2893861491048929792]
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
    (fastDot 100000000000000000000 10000000000 51708842263 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 51708842263 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (51708842263/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=51708842263) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right130

namespace RensLocation.Node741Right131

def data : List ℕ := [100000000000000000000, 17336303330674264064, 9511872323606009856, 6029943262403616768, 4085574365311365120, 2884010457414168576]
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
    (fastDot 100000000000000000000 10000000000 53145198992 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 53145198992 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (53145198992/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=53145198992) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right131

namespace RensLocation.Node741Right132

def data : List ℕ := [100000000000000000000, 16993766162692794368, 9356905462925543424, 5956718416496508928, 4053131432429224960, 2872372062114486784]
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
    (fastDot 100000000000000000000 10000000000 54621454519 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 54621454519 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (54621454519/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=54621454519) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right132

namespace RensLocation.Node741Right133

def data : List ℕ := [100000000000000000000, 16651961436380080128, 9200171259644987392, 5881109921031799808, 4018490412999643648, 2858972588715671040]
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
    (fastDot 100000000000000000000 10000000000 56138717144 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 56138717144 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (56138717144/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=56138717144) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right133

namespace RensLocation.Node741Right134

def data : List ℕ := [100000000000000000000, 16311274366939168768, 9041935665287721984, 5803280637462192128, 3981733073848404480, 2843842790572588032]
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
    (fastDot 100000000000000000000 10000000000 57698125953 6 71834842882694444445 coeff +
      (fastError 6 100000000000000000000 coeff : ℤ)*↑(sumN coeff 6)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 57698125953 6 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (57698125953/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=57698125953) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 6) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right134

namespace RensLocation.Node741Right135

def data : List ℕ := [100000000000000000000, 15972072679652524032, 8882459506038373376, 5723395532258124800, 3942945851346844672, 2827017799722084864, 2085616832713375488]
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
    (fastDot 100000000000000000000 10000000000 59300851673 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 59300851673 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (59300851673/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=59300851673) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right135

namespace RensLocation.Node741Right136

def data : List ℕ := [100000000000000000000, 15634706058784903168, 8721997598073298944, 5641620898085694464, 3902219430949249024, 2808537008243775488, 2079192377154834944]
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
    (fastDot 100000000000000000000 10000000000 60948097552 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 60948097552 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (60948097552/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=60948097552) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right136

namespace RensLocation.Node741Right137

def data : List ℕ := [100000000000000000000, 15299505730811285504, 8560797942206080000, 5558123588667248640, 3859648301452063744, 2788443921898660864, 2071480744060823296]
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
    (fastDot 100000000000000000000 10000000000 62641100261 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 62641100261 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (62641100261/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=62641100261) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right137

namespace RensLocation.Node741Right138

def data : List ℕ := [100000000000000000000, 14966784175017781248, 8399101000218778624, 5473070273866806272, 3815330288102304768, 2766785986214119936, 2062498525098512128]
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
    (fastDot 100000000000000000000 10000000000 64381130823 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 64381130823 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (64381130823/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=64381130823) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right138

namespace RensLocation.Node741Right139

def data : List ℕ := [100000000000000000000, 14636834955181189120, 8237139054783710208, 5386626721386180608, 3769366069166219776, 2743614385710974976, 2052265511366473472]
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
    (fastDot 100000000000000000000 10000000000 66169495567 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 66169495567 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (66169495567/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=66169495567) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right139

namespace RensLocation.Node741Right140

def data : List ℕ := [100000000000000000000, 14309932664388507648, 8075135653321406464, 5298957110642065408, 3721858680690271744, 2718983817388774912, 2040804652798430720]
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
    (fastDot 100000000000000000000 10000000000 68007537110 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 68007537110 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (68007537110/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=68007537110) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right140

namespace RensLocation.Node741Right141

def data : List ℕ := [100000000000000000000, 13986332975991519232, 7913305135820607488, 5210223384110278656, 3672913014517860864, 2692952240139578368, 2028141997407208960]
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
    (fastDot 100000000000000000000 10000000000 69896635362 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 69896635362 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (69896635362/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=69896635362) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right141

namespace RensLocation.Node741Right142

def data : List ℕ := [100000000000000000000, 13666272790318497792, 7751852244223542272, 5120584639913957376, 3622635314233379328, 2665580601975542272, 2014306609707309312]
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
    (fastDot 100000000000000000000 10000000000 71838208566 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 71838208566 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (71838208566/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=71838208566) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right142

namespace RensLocation.Node741Right143

def data : List ℕ := [100000000000000000000, 13349970471169159168, 7590971812434905088, 5030196569929331712, 3571132674318913024, 2636932547701619200, 1999330468160944896]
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
    (fastDot 100000000000000000000 10000000000 73833714359 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 73833714359 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (73833714359/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=73833714359) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right143
