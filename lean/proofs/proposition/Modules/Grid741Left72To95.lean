import FastUpper

namespace RensLocation.Node741Left72

def data : List ℕ := [100000000000000000000, 24415424096043180032, 8991922409019972608, 4002149450741702144, 2039758786530939648, 1152474399662359552, 705358951479015552]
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
    (fastDot 100000000000000000000 10000000000 9246454522 7 72036020201857678236 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(72036020201857678236:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 9246454522 7 100000000000000000000 72036020201857678236 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (9246454522/10000000000) (72036020201857678236/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=9246454522) (L:=72036020201857678236) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left72

namespace RensLocation.Node741Left73

def data : List ℕ := [100000000000000000000, 24570615852779601920, 9109240501072087040, 4073221355149330432, 2082252261256812544, 1178711804319112960, 722260795262252800]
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
    (fastDot 100000000000000000000 10000000000 9451569651 7 72105419920445846998 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(72105419920445846998:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 9451569651 7 100000000000000000000 72105419920445846998 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (9451569651/10000000000) (72105419920445846998/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=9451569651) (L:=72105419920445846998) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left73

namespace RensLocation.Node741Left74

def data : List ℕ := [100000000000000000000, 24709981073499987968, 9216974981411483648, 4139175961196463104, 2121944199984841216, 1203324759489788160, 738161573880551040]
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
    (fastDot 100000000000000000000 10000000000 9645316502 7 72166143345994331624 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(72166143345994331624:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 9645316502 7 100000000000000000000 72166143345994331624 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (9645316502/10000000000) (72166143345994331624/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=9645316502) (L:=72166143345994331624) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left74

namespace RensLocation.Node741Left75

def data : List ℕ := [100000000000000000000, 24835060653964709888, 9315761680830484480, 4200251789889345024, 2158925411444529920, 1226349412730466560, 753076445830642432, 491814830053779264]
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
    (fastDot 100000000000000000000 10000000000 9827784794 8 72219041428646747952 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(72219041428646747952:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 9827784794 8 100000000000000000000 72219041428646747952 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (9827784794/10000000000) (72219041428646747952/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=9827784794) (L:=72219041428646747952) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left75

namespace RensLocation.Node741Left76

def data : List ℕ := [100000000000000000000, 24947275259333980160, 9406226029330927616, 4256701411891613184, 2193301366688669184, 1247833024839648256, 767028440524835456, 501238332557372288]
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
    (fastDot 100000000000000000000 10000000000 9999155187 8 72264932356303428694 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(72264932356303428694:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 9999155187 8 100000000000000000000 72264932356303428694 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (9999155187/10000000000) (72264932356303428694/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=9999155187) (L:=72264932356303428694) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left76

namespace RensLocation.Node741Left77

def data : List ℕ := [100000000000000000000, 25047926345274777600, 9488975373516683264, 4308785235354130944, 2225188271194969088, 1267831578831870720, 780046971917360512, 510045596746802240, 350179041088228352]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 9 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 9
  · have h : ∀ j : Fin 9, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 10159685669 9 72304590473360131991 coeff +
      (fastError 9 100000000000000000000 coeff : ℤ)*↑(sumN coeff 9)) *
    (3*(72304590473360131991:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 10159685669 9 100000000000000000000 72304590473360131991 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (10159685669/10000000000) (72304590473360131991/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=10159685669) (L:=72304590473360131991) (by decide)
      (by decide) (by decide) (by decide : 0 < 9) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left77

namespace RensLocation.Node741Left78

def data : List ℕ := [100000000000000000000, 25138199693846536192, 9564593314618537984, 4356766340201104384, 2254709623376088832, 1286407613377723904, 792166459369193472, 518257114112932800, 355942248200651008]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 9 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 9
  · have h : ∀ j : Fin 9, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 10309698256 9 72338738620376418075 coeff +
      (fastError 9 100000000000000000000 coeff : ℤ)*↑(sumN coeff 9)) *
    (3*(72338738620376418075:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 10309698256 9 100000000000000000000 72338738620376418075 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (10309698256/10000000000) (72338738620376418075/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=10309698256) (L:=72338738620376418075) (by decide)
      (by decide) (by decide) (by decide : 0 < 9) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left78

namespace RensLocation.Node741Left79

def data : List ℕ := [100000000000000000000, 25219170730572050432, 9633635752248952832, 4400906277349742592, 2281993259855837440, 1303628301298488320, 803425077234739968, 525896217536007296, 361308971856400384]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 9 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 9
  · have h : ∀ j : Fin 9, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 10449566338 9 72368043455024427015 coeff +
      (fastError 9 100000000000000000000 coeff : ℤ)*↑(sumN coeff 9)) *
    (3*(72368043455024427015:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 10449566338 9 100000000000000000000 72368043455024427015 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (10449566338/10000000000) (72368043455024427015/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=10449566338) (L:=72368043455024427015) (by decide)
      (by decide) (by decide) (by decide : 0 < 9) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left79

namespace RensLocation.Node741Left80

def data : List ℕ := [100000000000000000000, 25291811023367499776, 9696628339875033088, 4441461736115159040, 2307168869444547072, 1319563779605587712, 813863644922409344, 532988329144053568, 366295996511591488, 261819673360418912]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 10 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 10
  · have h : ∀ j : Fin 10, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 10579702920 10 72393113275710767302 coeff +
      (fastError 10 100000000000000000000 coeff : ℤ)*↑(sumN coeff 10)) *
    (3*(72393113275710767302:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 10579702920 10 100000000000000000000 72393113275710767302 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (10579702920/10000000000) (72393113275710767302/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=10579702920) (L:=72393113275710767302) (by decide)
      (by decide) (by decide) (by decide : 0 < 10) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left80

namespace RensLocation.Node741Left81

def data : List ℕ := [100000000000000000000, 25356995477192671232, 9754065078956496896, 4478681971938054144, 2330365942251195392, 1334285724997584640, 823524660130181376, 539560295949376256, 370921235886510272, 265176021513846784]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 10 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 10
  · have h : ∀ j : Fin 10, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 10700549914 10 72414497864900566872 coeff +
      (fastError 10 100000000000000000000 coeff : ℤ)*↑(sumN coeff 10)) *
    (3*(72414497864900566872:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 10700549914 10 100000000000000000000 72414497864900566872 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (10700549914/10000000000) (72414497864900566872/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=10700549914) (L:=72414497864900566872) (by decide)
      (by decide) (by decide) (by decide : 0 < 10) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left81

namespace RensLocation.Node741Left82

def data : List ℕ := [100000000000000000000, 25415509852529971200, 9806407816701249536, 4512806890517015552, 2351712114994913792, 1347866162502955264, 832451472902277760, 545639814305099840, 375203323909199872, 268285101389324160, 198120605963936352]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 11 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 11
  · have h : ∀ j : Fin 11, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 10812568581 11 72432689898187989639 coeff +
      (fastError 11 100000000000000000000 coeff : ℤ)*↑(sumN coeff 11)) *
    (3*(72432689898187989639:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 10812568581 11 100000000000000000000 72432689898187989639 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (10812568581/10000000000) (72432689898187989639/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=10812568581) (L:=72432689898187989639) (by decide)
      (by decide) (by decide) (by decide : 0 < 11) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left82

namespace RensLocation.Node741Left83

def data : List ℕ := [100000000000000000000, 25468058323364323328, 9854086442070042624, 4544065687120227328, 2371331868510377472, 1360376489108689152, 840687593312695936, 551254940550984576, 379161263585996864, 271160330213795296, 200265756382955616]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 11 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 11
  · have h : ∀ j : Fin 11, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 10916231158 11 72448127507810802188 coeff +
      (fastError 11 100000000000000000000 coeff : ℤ)*↑(sumN coeff 11)) *
    (3*(72448127507810802188:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 10916231158 11 100000000000000000000 72448127507810802188 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (10916231158/10000000000) (72448127507810802188/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=10916231158) (L:=72448127507810802188) (by decide)
      (by decide) (by decide) (by decide : 0 < 11) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left83

namespace RensLocation.Node741Left84

def data : List ℕ := [100000000000000000000, 25515270864047435776, 9897499604027373568, 4572675945835377664, 2389345531487140864, 1371886690601912064, 848276122238402048, 556433682543331840, 382814130997498752, 273815230478185664, 202247207659029760, 153451057380919712]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 12 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 12
  · have h : ∀ j : Fin 12, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 11012013653 12 72461197642878119999 coeff +
      (fastError 12 100000000000000000000 coeff : ℤ)*↑(sumN coeff 12)) *
    (3*(72461197642878119999:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 11012013653 12 100000000000000000000 72461197642878119999 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (11012013653/10000000000) (72461197642878119999/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=11012013653) (L:=72461197642878119999) (by decide)
      (by decide) (by decide) (by decide : 0 < 12) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left84

namespace RensLocation.Node741Left85

def data : List ℕ := [100000000000000000000, 25557710322248654848, 9937015810506276864, 4598843115981619712, 2405868547661810688, 1382464729838352640, 855259293796222592, 561203665775595200, 386180830752165568, 276263248247866048, 204074840983569472, 154847533956575872]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 12 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 12
  · have h : ∀ j : Fin 12, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 11100389766 12 72472239928301106258 coeff +
      (fastError 12 100000000000000000000 coeff : ℤ)*↑(sumN coeff 12)) *
    (3*(72472239928301106258:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 11100389766 12 100000000000000000000 72472239928301106258 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (11100389766/10000000000) (72472239928301106258/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=11100389766) (L:=72472239928301106258) (by decide)
      (by decide) (by decide) (by decide : 0 < 12) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left85

namespace RensLocation.Node741Left86

def data : List ℕ := [100000000000000000000, 25595879083154337792, 9972974791727874048, 4622760291994098688, 2421010965750573056, 1392176084285650688, 861678117014638848, 565591866766625728, 389279898343526208, 278517605155151072, 205758392598937248, 156134194553486400, 121192715383984544]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 13 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 13
  · have h : ∀ j : Fin 13, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 11181825866 13 72481550780662888770 coeff +
      (fastError 13 100000000000000000000 coeff : ℤ)*↑(sumN coeff 13)) *
    (3*(72481550780662888770:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 11181825866 13 100000000000000000000 72481550780662888770 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (11181825866/10000000000) (72481550780662888770/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=11181825866) (L:=72481550780662888770) (by decide)
      (by decide) (by decide) (by decide : 0 < 13) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left86

namespace RensLocation.Node741Left87

def data : List ℕ := [100000000000000000000, 25630225265898475520, 10005689032010141696, 4644608231197459456, 2434877113696679936, 1401083410781367040, 867572103727473920, 569624405691128768, 392129344215991360, 280591180552511360, 207307363645509024, 157318236512351968, 122116268593060384, 96642342180935024]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 14 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 14
  · have h : ∀ j : Fin 14, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 11256776931 14 72489387591490080058 coeff +
      (fastError 14 100000000000000000000 coeff : ℤ)*↑(sumN coeff 14)) *
    (3*(72489387591490080058:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 11256776931 14 100000000000000000000 72489387591490080058 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (11256776931/10000000000) (72489387591490080058/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=11256776931) (L:=72489387591490080058) (by decide)
      (by decide) (by decide) (by decide : 0 < 14) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left87

namespace RensLocation.Node741Left88

def data : List ℕ := [100000000000000000000, 25661148428233056256, 10035445399279374336, 4664555556775740416, 2447565424849405440, 1409246318240418048, 872979070996452992, 573326390873367680, 394746534674747776, 282496420481922624, 208730950000355840, 158406633749426240, 122965332536805616, 97316521437871072]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 14 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 14
  · have h : ∀ j : Fin 14, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 11325683360 14 72495972836889153237 coeff +
      (fastError 14 100000000000000000000 coeff : ℤ)*↑(sumN coeff 14)) *
    (3*(72495972836889153237:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 11325683360 14 100000000000000000000 72495972836889153237 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (11325683360/10000000000) (72495972836889153237/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=11325683360) (L:=72495972836889153237) (by decide)
      (by decide) (by decide) (by decide : 0 < 14) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left88

namespace RensLocation.Node741Left89

def data : List ℕ := [100000000000000000000, 25689004769720004608, 10062506811120558080, 4682759097234719744, 2459168384703577600, 1416721228877522688, 877935005841583488, 576721807195565056, 397148104267455616, 284245269691939456, 210037989374068384, 159406095212294432, 123745113828236704, 97935744895846560, 78812269310503712]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 15 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 15
  · have h : ∀ j : Fin 15, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 11388968546 15 72501498010996517355 coeff +
      (fastError 15 100000000000000000000 coeff : ℤ)*↑(sumN coeff 15)) *
    (3*(72501498010996517355:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 11388968546 15 100000000000000000000 72501498010996517355 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (11388968546/10000000000) (72501498010996517355/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=11388968546) (L:=72501498010996517355) (by decide)
      (by decide) (by decide) (by decide : 0 < 15) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left89

namespace RensLocation.Node741Left90

def data : List ℕ := [100000000000000000000, 25714111851262304256, 10087113901472501760, 4699364329131606016, 2469772575614750208, 1423561313551933696, 882473983075161344, 579833442371769856, 399349895522330816, 285849123803857536, 211236923557813760, 160323034956796736, 124460593405739072, 98503954338900288, 79270582863839040, 64724642789750408]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 16 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 16
  · have h : ∀ j : Fin 16, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 11447037126 16 72506127316739130378 coeff +
      (fastError 16 100000000000000000000 coeff : ℤ)*↑(sumN coeff 16)) *
    (3*(72506127316739130378:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 11447037126 16 100000000000000000000 72506127316739130378 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (11447037126/10000000000) (72506127316739130378/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=11447037126) (L:=72506127316739130378) (by decide)
      (by decide) (by decide) (by decide : 0 < 16) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left90

namespace RensLocation.Node741Left91

def data : List ℕ := [100000000000000000000, 25736752845023043584, 10109486649530329088, 4714505887499111424, 2479458794745122816, 1429816485026384640, 886628125595456000, 582682843925542144, 401366921073516736, 287318798070758816, 212335773201560928, 161163551866243104, 125116510164585808, 99024901571742816, 79690799409630320, 65068286090957128, 53809153183255848]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 17 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 17
  · have h : ∀ j : Fin 17, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 11500273796 17 72510001071026811293 coeff +
      (fastError 17 100000000000000000000 coeff : ℤ)*↑(sumN coeff 17)) *
    (3*(72510001071026811293:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 11500273796 17 100000000000000000000 72510001071026811293 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (11500273796/10000000000) (72510001071026811293/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=11500273796) (L:=72510001071026811293) (by decide)
      (by decide) (by decide) (by decide : 0 < 17) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left91

namespace RensLocation.Node741Left92

def data : List ℕ := [100000000000000000000, 25757180348960161792, 10129825954335584256, 4728308122985713664, 2488302229393871872, 1435533438370553600, 890427599928279808, 585290301965485056, 403213344748060608, 288664510268736896, 213342123307355136, 161933417639080640, 125717351077284192, 99502140285869408, 80075779519457824, 65383126492975544, 54069784633225552]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 17 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 17
  · have h : ∀ j : Fin 17, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 11549042615 17 72513238805192099640 coeff +
      (fastError 17 100000000000000000000 coeff : ℤ)*↑(sumN coeff 17)) *
    (3*(72513238805192099640:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 11549042615 17 100000000000000000000 72513238805192099640 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (11549042615/10000000000) (72513238805192099640/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=11549042615) (L:=72513238805192099640) (by decide)
      (by decide) (by decide) (by decide : 0 < 17) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left92

namespace RensLocation.Node741Left93

def data : List ℕ := [100000000000000000000, 25775619794949283840, 10148315136859213824, 4740885683892083712, 2496372673155363328, 1440755727104852992, 893900639268377216, 587674852417975936, 404902477843585728, 289895874987030144, 214263117405823648, 162638071499310016, 126267346602304688, 99939022148386672, 80428221819212448, 65671367831260648, 54308403506948864, 45419232465222752]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 18 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 18
  · have h : ∀ j : Fin 18, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 11593686709 18 72515942055280502831 coeff +
      (fastError 18 100000000000000000000 coeff : ℤ)*↑(sumN coeff 18)) *
    (3*(72515942055280502831:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 11593686709 18 100000000000000000000 72515942055280502831 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (11593686709/10000000000) (72515942055280502831/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=11593686709) (L:=72515942055280502831) (by decide)
      (by decide) (by decide) (by decide : 0 < 18) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left93

namespace RensLocation.Node741Left94

def data : List ℕ := [100000000000000000000, 25792272483897401344, 10165121359503403008, 4752344107252375552, 2503734770119468032, 1445523866009952512, 897073587741694464, 589854296336252928, 406446787477388480, 291021907042708096, 215105458718064000, 163282620334059296, 126770470372723824, 100338696314561888, 80750662454623056, 65935081601243696, 54526723013922080, 45601941714228136, 38521183119981872]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 19 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 19
  · have h : ∀ j : Fin 19, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 11634528300 19 72518196848825371410 coeff +
      (fastError 19 100000000000000000000 coeff : ℤ)*↑(sumN coeff 19)) *
    (3*(72518196848825371410:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 11634528300 19 100000000000000000000 72518196848825371410 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (11634528300/10000000000) (72518196848825371410/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=11634528300) (L:=72518196848825371410) (by decide)
      (by decide) (by decide) (by decide : 0 < 19) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left94

namespace RensLocation.Node741Left95

def data : List ℕ := [100000000000000000000, 25807318286450782208, 10180396962347116544, 4762780410166868992, 2510448278927112192, 1449875454463792896, 899970961519212288, 591845232186315904, 407857914776982656, 292051032382951936, 215875417075381952, 163871843318727776, 127230442431884176, 100704111782552560, 81045476863674528, 66176208331138960, 54726348233080472, 45769008938181584, 38662366808195848, 32952687682638896]
def coeff (i : ℕ) := data[i]?.getD 0

lemma support (i : ℕ) (hi : 20 ≤ i) : coeff i = 0 := by
  unfold coeff
  rw [List.getElem?_eq_none (show data.length ≤ i from hi)]
  rfl

lemma bound (i : ℕ) : coeff i ≤ 100000000000000000000 := by
  by_cases hi : i < 20
  · have h : ∀ j : Fin 20, coeff j.val ≤ 100000000000000000000 := by decide
    exact h ⟨i,hi⟩
  rw [support i (by omega)]
  exact Nat.zero_le _

lemma numeric :
    (fastDot 100000000000000000000 10000000000 11671869006 20 72520075903183785513 coeff +
      (fastError 20 100000000000000000000 coeff : ℤ)*↑(sumN coeff 20)) *
    (3*(72520075903183785513:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 11671869006 20 100000000000000000000 72520075903183785513 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (11671869006/10000000000) (72520075903183785513/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=11671869006) (L:=72520075903183785513) (by decide)
      (by decide) (by decide) (by decide : 0 < 20) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Left95
