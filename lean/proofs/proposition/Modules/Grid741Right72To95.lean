import FastUpper

namespace RensLocation.Node741Right72

def data : List ℕ := [100000000000000000000, 26189871283499106304, 10607286864673327104, 5063514698366938112, 2707399544317901312, 1579073502635709696, 986713418456984576, 651802498475960064, 450532917400057408, 323267583073925184, 239281678672927872, 181812455982416832, 141252117401756768, 111853102749183184, 90046311994884096, 73541595005620176]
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
    (fastDot 100000000000000000000 10000000000 12811924514 16 72493552069591135347 coeff +
      (fastError 16 100000000000000000000 coeff : ℤ)*↑(sumN coeff 16)) *
    (3*(72493552069591135347:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 12811924514 16 100000000000000000000 72493552069591135347 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (12811924514/10000000000) (72493552069591135347/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=12811924514) (L:=72493552069591135347) (by decide)
      (by decide) (by decide) (by decide : 0 < 16) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right72

namespace RensLocation.Node741Right73

def data : List ℕ := [100000000000000000000, 26211722525159727104, 10634754384912896000, 5083531423396747264, 2720761189870775296, 1587949891397338112, 992725351804079360, 655983820554527360, 453522208383186240, 325461228473681920, 240930306464355232, 183078266395436032, 142242676228893824, 112641466287401120, 90683230106486016]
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
    (fastDot 100000000000000000000 10000000000 12892655744 15 72485514100278657777 coeff +
      (fastError 15 100000000000000000000 coeff : ℤ)*↑(sumN coeff 15)) *
    (3*(72485514100278657777:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 12892655744 15 100000000000000000000 72485514100278657777 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (12892655744/10000000000) (72485514100278657777/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=12892655744) (L:=72485514100278657777) (by decide)
      (by decide) (by decide) (by decide : 0 < 15) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right73

namespace RensLocation.Node741Right74

def data : List ℕ := [100000000000000000000, 26235303908709490688, 10664937401149732864, 5105631355206192128, 2735552251427692032, 1597792959437213952, 999400101882426624, 660630146910487424, 456846006203591360, 327901449909711936, 242764855485318272, 184487171359148352, 143345414842566992, 113519231714445792, 91392449798111520]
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
    (fastDot 100000000000000000000 10000000000 12982569349 15 72475602936080640071 coeff +
      (fastError 15 100000000000000000000 coeff : ℤ)*↑(sumN coeff 15)) *
    (3*(72475602936080640071:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 12982569349 15 100000000000000000000 72475602936080640071 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (12982569349/10000000000) (72475602936080640071/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=12982569349) (L:=72475602936080640071) (by decide)
      (by decide) (by decide) (by decide : 0 < 15) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right74

namespace RensLocation.Node741Right75

def data : List ℕ := [100000000000000000000, 26260676689286381568, 10698093682418759680, 5130037330507209728, 2751934639069964288, 1608716136068180224, 1006817306723913472, 665798276921983872, 460545651735063680, 330618979618563712, 244808641505206208, 186057197719985760, 144574513524946848, 114497728955621376]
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
    (fastDot 100000000000000000000 10000000000 13082837593 14 72463358556460511744 coeff +
      (fastError 14 100000000000000000000 coeff : ℤ)*↑(sumN coeff 14)) *
    (3*(72463358556460511744:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 13082837593 14 100000000000000000000 72463358556460511744 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (13082837593/10000000000) (72463358556460511744/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=13082837593) (L:=72463358556460511744) (by decide)
      (by decide) (by decide) (by decide : 0 < 14) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right75

namespace RensLocation.Node741Right76

def data : List ℕ := [100000000000000000000, 26287879255010738176, 10734501552361922560, 5156996745977686016, 2770090317330930176, 1620847837323828480, 1015067567340463360, 671553049061299584, 464668451780399296, 333649046884655424, 247088426761771808, 187809056956056480, 145946276149349760, 115589991830078736]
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
    (fastDot 100000000000000000000 10000000000 13194811848 14 72448199326965215470 coeff +
      (fastError 14 100000000000000000000 coeff : ℤ)*↑(sumN coeff 14)) *
    (3*(72448199326965215470:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 13194811848 14 100000000000000000000 72448199326965215470 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (13194811848/10000000000) (72448199326965215470/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=13194811848) (L:=72448199326965215470) (by decide)
      (by decide) (by decide) (by decide : 0 < 14) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right76

namespace RensLocation.Node741Right77

def data : List ℕ := [100000000000000000000, 26316916712325029888, 10774459974758572032, 5186784191297420288, 2790224065526637056, 1634333767931800064, 1024254241405033728, 677968710735670144, 469268724209932864, 337032181423022208, 249635044443541312, 189766636724355520, 147479522053445056]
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
    (fastDot 100000000000000000000 10000000000 13320056803 13 72429386584921271418 coeff +
      (fastError 13 100000000000000000000 coeff : ℤ)*↑(sumN coeff 13)) *
    (3*(72429386584921271418:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 13320056803 13 100000000000000000000 72429386584921271418 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (13320056803/10000000000) (72429386584921271418/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=13320056803) (L:=72429386584921271418) (by decide)
      (by decide) (by decide) (by decide : 0 < 13) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right77

namespace RensLocation.Node741Right78

def data : List ℕ := [100000000000000000000, 26347746923845406720, 10818287876855044096, 5219704248950867968, 2812566638286894080, 1649339628647182592, 1034495583674551040, 685130568023857792, 474409064551561792, 340815191328101440, 252484161338533760, 191957602616813728, 149196066652600800]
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
    (fastDot 100000000000000000000 10000000000 13460392830 13 72405977638177549755 coeff +
      (fastError 13 100000000000000000000 coeff : ℤ)*↑(sumN coeff 13)) *
    (3*(72405977638177549755:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 13460392830 13 100000000000000000000 72405977638177549755 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (13460392830/10000000000) (72405977638177549755/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=13460392830) (L:=72405977638177549755) (by decide)
      (by decide) (by decide) (by decide : 0 < 13) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right78

namespace RensLocation.Node741Right79

def data : List ℕ := [100000000000000000000, 26380261787411275776, 10866322318414997504, 5256094394862219264, 2837378372590380032, 1666054305038307584, 1045927309064481280, 693136981624531200, 480161889107282112, 345052360436327552, 255677214968305472, 194414139583588992]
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
    (fastDot 100000000000000000000 10000000000 13617948878 12 72376762863180850073 coeff +
      (fastError 12 100000000000000000000 coeff : ℤ)*↑(sumN coeff 12)) *
    (3*(72376762863180850073:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 13617948878 12 100000000000000000000 72376762863180850073 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (13617948878/10000000000) (72376762863180850073/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=13617948878) (L:=72376762863180850073) (by decide)
      (by decide) (by decide) (by decide : 0 < 12) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right79

namespace RensLocation.Node741Right80

def data : List ℕ := [100000000000000000000, 26414262092957409280, 10918914929884246016, 5296327872924011520, 2864953277870192640, 1684693623563507712, 1058705669984766720, 702101791492909568, 486611324291149568, 349806922499443200, 259262572055327936, 197173871239088576]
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
    (fastDot 100000000000000000000 10000000000 13795229063 12 72340180757658585948 coeff +
      (fastError 12 100000000000000000000 coeff : ℤ)*↑(sumN coeff 12)) *
    (3*(72340180757658585948:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 13795229063 12 100000000000000000000 72340180757658585948 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (13795229063/10000000000) (72340180757658585948/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=13795229063) (L:=72340180757658585948) (by decide)
      (by decide) (by decide) (by decide : 0 < 12) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right80

namespace RensLocation.Node741Right81

def data : List ℕ := [100000000000000000000, 26449423665837891584, 10976425784202547200, 5340816328598093824, 2895623629844374016, 1705504772843734784, 1073011160591245440, 712157274783564928, 493855532150673664, 355152887096607808, 263296969962450144]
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
    (fastDot 100000000000000000000 10000000000 13995197277 11 72294202078386630975 coeff +
      (fastError 11 100000000000000000000 coeff : ℤ)*↑(sumN coeff 11)) *
    (3*(72294202078386630975:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 13995197277 11 100000000000000000000 72294202078386630975 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (13995197277/10000000000) (72294202078386630975/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=13995197277) (L:=72294202078386630975) (by decide)
      (by decide) (by decide) (by decide : 0 < 11) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right81

namespace RensLocation.Node741Right82

def data : List ℕ := [100000000000000000000, 26485251604964282368, 11039213472378644480, 5390011837967068160, 2929765048600021504, 1728771493131323648, 1089052982378633216, 723457767687087744, 502009587077493376, 361177314510485120, 267847321901849536]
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
    (fastDot 100000000000000000000 10000000000 14221385745 11 72236170094769267516 coeff +
      (fastError 11 100000000000000000000 coeff : ℤ)*↑(sumN coeff 11)) *
    (3*(72236170094769267516:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 14221385745 11 100000000000000000000 72236170094769267516 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (14221385745/10000000000) (72236170094769267516/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=14221385745) (L:=72236170094769267516) (by decide)
      (by decide) (by decide) (by decide : 0 < 11) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right82

namespace RensLocation.Node741Right83

def data : List ℕ := [100000000000000000000, 26521018136818757632, 11107619569181804544, 5444407735356963840, 2967801968358929408, 1754820133310593792, 1107074429373839872, 736184114103834880, 511209051405306176, 367983166630134528, 272992992750820640]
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
    (fastDot 100000000000000000000 10000000000 14478035785 11 72162577713453556976 coeff +
      (fastError 11 100000000000000000000 coeff : ℤ)*↑(sumN coeff 11)) *
    (3*(72162577713453556976:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 14478035785 11 100000000000000000000 72162577713453556976 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (14478035785/10000000000) (72162577713453556976/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=14478035785) (L:=72162577713453556976) (by decide)
      (by decide) (by decide) (by decide : 0 < 11) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right83

namespace RensLocation.Node741Right84

def data : List ℕ := [100000000000000000000, 26555677744152195072, 11181944798504749056, 5504537271683584000, 3010213274735941632, 1784026651282615040, 1127359373406890624, 750549142779142016, 521614439516371520, 375692900538666752]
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
    (fastDot 100000000000000000000 10000000000 14770282433 10 72068752458563686364 coeff +
      (fastError 10 100000000000000000000 coeff : ℤ)*↑(sumN coeff 10)) *
    (3*(72068752458563686364:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 14770282433 10 100000000000000000000 72068752458563686364 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (14770282433/10000000000) (72068752458563686364/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=14770282433) (L:=72068752458563686364) (by decide)
      (by decide) (by decide) (by decide : 0 < 10) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right84

namespace RensLocation.Node741Right85

def data : List ℕ := [100000000000000000000, 26587750502360141824, 11262412864102098944, 5570968530672934912, 3057537644830444544, 1816824565326297344, 1150240039291665536, 766804415510534016, 533416810892484160, 384453022222244992]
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
    (fastDot 100000000000000000000 10000000000 15104399610 10 71948404814418427612 coeff +
      (fastError 10 100000000000000000000 coeff : ℤ)*↑(sumN coeff 10)) *
    (3*(71948404814418427612:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 15104399610 10 100000000000000000000 71948404814418427612 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (15104399610/10000000000) (71948404814418427612/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=15104399610) (L:=71948404814418427612) (by decide)
      (by decide) (by decide) (by decide : 0 < 10) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right85

namespace RensLocation.Node741Right86

def data : List ℕ := [100000000000000000000, 26615160551037120512, 11349115867947835392, 5644293066865723392, 3110377714211851776, 1853713722731411712, 1176106245875414784, 785248531148585216, 546844795501415616, 394439884933045696]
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
    (fastDot 100000000000000000000 10000000000 15488130148 10 71834842882694444445 coeff +
      (fastError 10 100000000000000000000 coeff : ℤ)*↑(sumN coeff 10)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 15488130148 10 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (15488130148/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=15488130148) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 10) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right86

namespace RensLocation.Node741Right87

def data : List ℕ := [100000000000000000000, 26634607688427319296, 11439360390920687616, 5722829259710831616, 3167728006429883904, 1894086017742236416, 1204578940690703104, 805636392841650176, 561733847268779968]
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
    (fastDot 100000000000000000000 10000000000 15918355985 9 71834842882694444445 coeff +
      (fastError 9 100000000000000000000 coeff : ℤ)*↑(sumN coeff 9)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 15918355985 9 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (15918355985/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=15918355985) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 9) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right87

namespace RensLocation.Node741Right88

def data : List ℕ := [100000000000000000000, 26642948843650854912, 11524784871656185856, 5799624412704044032, 3224623500799746048, 1934498910016448512, 1233257878308198400, 826264558484381440, 576848652084741760]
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
    (fastDot 100000000000000000000 10000000000 16360532540 9 71834842882694444445 coeff +
      (fastError 9 100000000000000000000 coeff : ℤ)*↑(sumN coeff 9)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 16360532540 9 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (16360532540/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=16360532540) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 9) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right88

namespace RensLocation.Node741Right89

def data : List ℕ := [100000000000000000000, 26640032610013114368, 11605208217954045952, 5874543761032518656, 3280978186202610176, 1974900950732055040, 1262113319602739712, 847116207927569408]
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
    (fastDot 100000000000000000000 10000000000 16814991777 8 71834842882694444445 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 16814991777 8 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (16814991777/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=16814991777) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right89

namespace RensLocation.Node741Right90

def data : List ℕ := [100000000000000000000, 26625718565783957504, 11680452884456982528, 5947451938899572736, 3336704172480093696, 2015238698739902208, 1291113848051864576, 868173239567269376]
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
    (fastDot 100000000000000000000 10000000000 17282074881 8 71834842882694444445 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 17282074881 8 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (17282074881/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=17282074881) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right90

namespace RensLocation.Node741Right91

def data : List ℕ := [100000000000000000000, 26599878817187532800, 11750345652687271936, 6018213375075506176, 3391711898900663808, 2055456816816138240, 1320226401891083008, 889416270616837632]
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
    (fastDot 100000000000000000000 10000000000 17762132516 8 71834842882694444445 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 17762132516 8 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (17762132516/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=17762132516) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right91

namespace RensLocation.Node741Right92

def data : List ℕ := [100000000000000000000, 26562399606258978816, 11814718450689316864, 6086692714972448768, 3445910361513550336, 2095498182455524096, 1349416316663228416, 910824644279653376]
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
    (fastDot 100000000000000000000 10000000000 18255525085 8 71834842882694444445 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 18255525085 8 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (18255525085/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=18255525085) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right92

namespace RensLocation.Node741Right93

def data : List ℕ := [100000000000000000000, 26513182958163685376, 11873409207123523584, 6152755268984171520, 3499207359692201984, 2135304013839261440, 1378647378934386432, 932376444562799488]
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
    (fastDot 100000000000000000000 10000000000 18762623003 8 71834842882694444445 coeff +
      (fastError 8 100000000000000000000 coeff : ℤ)*↑(sumN coeff 8)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 18762623003 8 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (18762623003/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=18762623003) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 8) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right93

namespace RensLocation.Node741Right94

def data : List ℕ := [100000000000000000000, 26452148341222432768, 11926262730903943168, 6216267483537103872, 3551509759658219008, 2174814009772389632, 1407881890635455488]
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
    (fastDot 100000000000000000000 10000000000 19283806975 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 19283806975 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (19283806975/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=19283806975) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right94

namespace RensLocation.Node741Right95

def data : List ℕ := [100000000000000000000, 26379234311784853504, 11973131608523139072, 6277097432457314304, 3602723773624610304, 2213966502947327488, 1437080743883872768]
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
    (fastDot 100000000000000000000 10000000000 19819468279 7 71834842882694444445 coeff +
      (fastError 7 100000000000000000000 coeff : ℤ)*↑(sumN coeff 7)) *
    (3*(71834842882694444445:ℤ)-2*100000000000000000000) + 3*(fastRem 100000000000000000000 10000000000 19819468279 7 100000000000000000000 71834842882694444445 coeff:ℤ) ≤ 0 := by
  decide +kernel

theorem upper (N : ℕ) (x : ℕ → ℝ) :
    form (Finset.range N) (19819468279/10000000000) (71834842882694444445/100000000000000000000) x ≤ 0 := by
  simpa only [Nat.cast_ofNat] using
    fastUpper (S:=100000000000000000000) (T:=10000000000) (t:=19819468279) (L:=71834842882694444445) (by decide)
      (by decide) (by decide) (by decide : 0 < 7) (by decide) coeff bound support
      (by decide) numeric N x
end RensLocation.Node741Right95
