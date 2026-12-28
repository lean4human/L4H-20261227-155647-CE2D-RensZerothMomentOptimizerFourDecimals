import FastUpper

namespace RensLocation.Node741Right144

def data : List ℕ := [100000000000000000000, 13037626161109762048, 7430848532840346624, 4939210945598766080, 3518512546937477120, 2607074109637409792, 1983248341684052224]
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
    (fastDot 100000000000000000000 10000000000 75884650868 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 75884650868 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (75884650868/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=75884650868) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right144

namespace RensLocation.Node741Right145

def data : List ℕ := [100000000000000000000, 12729422168010741760, 7271656796286969856, 4847775153799706624, 3464882261019562496, 2576073384541513728, 1966097645751532800]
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
    (fastDot 100000000000000000000 10000000000 77992557836 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 77992557836 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (77992557836/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=77992557836) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right145

namespace RensLocation.Node741Right146

def data : List ℕ := [100000000000000000000, 12425523414814572544, 7113560601696228352, 4756031784248358912, 3410348557959909376, 2544000200093200896, 1947918279019132672]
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
    (fastDot 100000000000000000000 10000000000 80159017775 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 80159017775 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (80159017775/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=80159017775) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right146

namespace RensLocation.Node741Right147

def data : List ℕ := [100000000000000000000, 12126077942762452992, 6956713530054585344, 4664118268623566848, 3355017147513714688, 2510925774241230848, 1928752441641142016]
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
    (fastDot 100000000000000000000 10000000000 82385657157 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 82385657157 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (82385657157/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=82385657157) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right147

namespace RensLocation.Node741Right148

def data : List ℕ := [100000000000000000000, 11831217461683027968, 6801258778809658368, 4572166571836132864, 3298992287579155456, 2476922371106242048, 1908644436970445824]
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
    (fastDot 100000000000000000000 10000000000 84674147633 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 84674147633 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (84674147633/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=84674147633) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right148

namespace RensLocation.Node741Right149

def data : List ℕ := [100000000000000000000, 11541057938536509440, 6647329251071343616, 4480302934443705856, 3242376390611931136, 2442062956854660608, 1887640458490821120]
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
    (fastDot 100000000000000000000 10000000000 87026207289 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 87026207289 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (87026207289/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=87026207289) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right149

namespace RensLocation.Node741Right150

def data : List ℕ := [100000000000000000000, 11255700217665933312, 6495047694861838336, 4388647665214318080, 3185269659250979840, 2406420859083358208, 1865788364205694208]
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
    (fastDot 100000000000000000000 10000000000 89443601935 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 89443601935 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (89443601935/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=89443601935) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right150

namespace RensLocation.Node741Right151

def data : List ℕ := [100000000000000000000, 10975230665440862208, 6344526886991969280, 4297314981986512896, 3127769753005960192, 2370069432985890304, 1843137440848794112]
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
    (fastDot 100000000000000000000 10000000000 91928146432 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 91928146432 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (91928146432/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=91928146432) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right151

namespace RensLocation.Node741Right152

def data : List ℕ := [100000000000000000000, 10699721833463687168, 6195869856715971584, 4206412898876753408, 3069971487545699328, 2333081737495010304, 1819738160516416512]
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
    (fastDot 100000000000000000000 10000000000 94481706054 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 94481706054 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (94481706054/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=94481706054) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right152

namespace RensLocation.Node741Right153

def data : List ℕ := [100000000000000000000, 10429233134205931520, 6049170143998405632, 4116043157287127040, 3011966567474815488, 2295530224251421440, 1795641932366258688]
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
    (fastDot 100000000000000000000 10000000000 97106197888 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 97106197888 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (97106197888/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=97106197888) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right153

namespace RensLocation.Node741Right154

def data : List ℕ := [100000000000000000000, 10163811523743279104, 5904512087544232960, 4026301197986204672, 2953843353069532160, 2257486441994894336, 1770900852095650304]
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
    (fastDot 100000000000000000000 10000000000 99803592273 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 99803592273 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (99803592273/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=99803592273) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right154

namespace RensLocation.Node741Right155

def data : List ℕ := [100000000000000000000, 9903492186619496448, 5761971137865238528, 3937276171273945088, 2895686660960043008, 2219020758622775296, 1745567451878729472]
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
    (fastDot 100000000000000000000 10000000000 102575914280 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 102575914280 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (102575914280/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=102575914280) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right155

namespace RensLocation.Node741Right156

def data : List ℕ := [100000000000000000000, 9648299218760196096, 5621614191110812672, 3849050982231557632, 2837577598424226816, 2180202102871774720, 1719694453411685120]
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
    (fastDot 100000000000000000000 10000000000 105425245231 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 105425245231 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (105425245231/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=105425245231) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right156

namespace RensLocation.Node741Right157

def data : List ℕ := [100000000000000000000, 9398246303968112640, 5483499939177628672, 3761702367670069248, 2779593430389999104, 2141097727086208000, 1693334526507529472]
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
    (fastDot 100000000000000000000 10000000000 108353724264 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 108353724264 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (108353724264/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=108353724264) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right157

namespace RensLocation.Node741Right158

def data : List ℕ := [100000000000000000000, 9153337381297592320, 5347679232608342016, 3675301001800609792, 2721807478205696512, 2101772992359983104, 1666540055640564736]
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
    (fastDot 100000000000000000000 10000000000 111363549937 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 111363549937 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (111363549937/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=111363549937) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right158

namespace RensLocation.Node741Right159

def data : List ℕ := [100000000000000000000, 8913567299653709824, 5214195452320234496, 3589911627182922752, 2664289048642533888, 2062291176768337920, 1639362916497365504]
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
    (fastDot 100000000000000000000 10000000000 114456981879 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 114456981879 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (114456981879/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=114456981879) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right159

namespace RensLocation.Node741Right160

def data : List ℕ := [100000000000000000000, 8678922457297128448, 5083084887006754816, 3505593207872890368, 2607103391559685632, 2022713307185893632, 1611854264439803136]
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
    (fastDot 100000000000000000000 10000000000 117636342486 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 117636342486 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (117636342486/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=117636342486) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right160

namespace RensLocation.Node741Right161

def data : List ℕ := [100000000000000000000, 8449381423918162944, 4954377113134151680, 3422399101639366144, 2550311684383096832, 1983098014795075840, 1584064336486636032]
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
    (fastDot 100000000000000000000 10000000000 120904018665 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 120904018665 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (120904018665/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=120904018665) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right161

namespace RensLocation.Node741Right162

def data : List ℕ := [100000000000000000000, 8224915543457611776, 4828095374834106368, 3340377248286988800, 2493971041435072512, 1943501414098232320, 1556042268155218432]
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
    (fastDot 100000000000000000000 10000000000 124262463627 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 124262463627 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (124262463627/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=124262463627) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right162

namespace RensLocation.Node741Right163

def data : List ℕ := [100000000000000000000, 8005489516387649536, 4704256961399559168, 3259570371339739136, 2438134546104045056, 1903977005005324800, 1527835926250645760]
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
    (fastDot 100000000000000000000 10000000000 127714198727 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 127714198727 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (127714198727/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=127714198727) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right163

namespace RensLocation.Node741Right164

def data : List ℕ := [100000000000000000000, 7791061959915920384, 4582873580058490880, 3180016190296812544, 2382851303642304512, 1864575597221765376, 1499491758337017600, 1228725393974736640]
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
    (fastDot 100000000000000000000 10000000000 131261815357 8 71834842882694444445 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 131261815357 8 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (131261815357/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=131261815357) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right164

namespace RensLocation.Node741Right165

def data : List ℕ := [100000000000000000000, 7581585945212568576, 4463951722167580672, 3101747640973339648, 2328166512438951424, 1825345256003661056, 1471054659388555776, 1208086784499582720]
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
    (fastDot 100000000000000000000 10000000000 134907976894 8 71834842882694444445 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 134907976894 8 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (134907976894/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=134907976894) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right165

namespace RensLocation.Node741Right166

def data : List ℕ := [100000000000000000000, 7377009511483750400, 4347493021490180608, 3024793101799114752, 2274121551746522624, 1786331268256345344, 1442567855919063808, 1187238596456669184]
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
    (fastDot 100000000000000000000 10000000000 138655420696 8 71834842882694444445 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 138655420696 8 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (138655420696/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=138655420696) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right166

namespace RensLocation.Node741Right167

def data : List ℕ := [100000000000000000000, 7177276155783963648, 4233494602808001536, 2949176623709916672, 2220754083578907904, 1747576127595416832, 1414072807490505728, 1166217720411830784]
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
    (fastDot 100000000000000000000 10000000000 142506960159 8 71834842882694444445 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 142506960159 8 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (142506960159/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=142506960159) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right167
