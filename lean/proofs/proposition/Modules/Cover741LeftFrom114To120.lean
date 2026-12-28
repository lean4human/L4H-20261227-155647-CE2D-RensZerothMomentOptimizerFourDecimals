import ScaleInterval
import Grid741Left115To120
import Grid741Left96To114
namespace RensLocation.Cover741LeftFrom114To120

lemma step114 : covers (72529287327000000000/100000000000000000000) (11991954269/10000000000) (11997755044/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=11991954269) (b:=11997755044)
    (l:=72529032769857206591) (r:=72529076942034097265) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left114.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left115.upper) (by decide)

lemma step115 : covers (72529287327000000000/100000000000000000000) (11997755044/10000000000) (12003030674/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=11997755044) (b:=12003030674)
    (l:=72529076942034097265) (r:=72529113463109016357) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left115.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left116.upper) (by decide)

lemma step116 : covers (72529287327000000000/100000000000000000000) (12003030674/10000000000) (12007828334/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12003030674) (b:=12007828334)
    (l:=72529113463109016357) (r:=72529143654875151605) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left116.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left117.upper) (by decide)

lemma step117 : covers (72529287327000000000/100000000000000000000) (12007828334/10000000000) (12012191024/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12007828334) (b:=12012191024)
    (l:=72529143654875151605) (r:=72529168611631299207) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left117.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left118.upper) (by decide)

lemma step118 : covers (72529287327000000000/100000000000000000000) (12012191024/10000000000) (12016157930/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12012191024) (b:=12016157930)
    (l:=72529168611631299207) (r:=72529189239135891342) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left118.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left119.upper) (by decide)

lemma step119 : covers (72529287327000000000/100000000000000000000) (12016157930/10000000000) (12019764751/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12016157930) (b:=12019764751)
    (l:=72529189239135891342) (r:=72529206286918042698) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left119.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left120.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (11991954269/10000000000) (12019764751/10000000000) :=
  (glue (glue step114 (glue step115 step116)) (glue step117 (glue step118 step119)))
end RensLocation.Cover741LeftFrom114To120
