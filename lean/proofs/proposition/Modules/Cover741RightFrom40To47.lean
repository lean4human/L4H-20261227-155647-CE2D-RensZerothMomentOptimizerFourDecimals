import ScaleInterval
import Grid741Right37To40
import Grid741Right41To47
namespace RensLocation.Cover741RightFrom40To47

lemma step40 : covers (72529287327000000000/100000000000000000000) (12089290014/10000000000) (12092666588/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12089290014) (b:=12092666588)
    (l:=72529217117863340535) (r:=72529202258977639328) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right40.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right41.upper) (by decide)

lemma step41 : covers (72529287327000000000/100000000000000000000) (12092666588/10000000000) (12096384370/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12092666588) (b:=12096384370)
    (l:=72529202258977639328) (r:=72529184250124351977) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right41.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right42.upper) (by decide)

lemma step42 : covers (72529287327000000000/100000000000000000000) (12096384370/10000000000) (12100478059/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12096384370) (b:=12100478059)
    (l:=72529184250124351977) (r:=72529162421777613900) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right42.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right43.upper) (by decide)

lemma step43 : covers (72529287327000000000/100000000000000000000) (12100478059/10000000000) (12104985930/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12100478059) (b:=12104985930)
    (l:=72529162421777613900) (r:=72529135961511635842) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right43.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right44.upper) (by decide)

lemma step44 : covers (72529287327000000000/100000000000000000000) (12104985930/10000000000) (12109950212/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12104985930) (b:=12109950212)
    (l:=72529135961511635842) (r:=72529103883305520749) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right44.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right45.upper) (by decide)

lemma step45 : covers (72529287327000000000/100000000000000000000) (12109950212/10000000000) (12115417506/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12109950212) (b:=12115417506)
    (l:=72529103883305520749) (r:=72529064990204779075) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right45.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right46.upper) (by decide)

lemma step46 : covers (72529287327000000000/100000000000000000000) (12115417506/10000000000) (12121439257/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12115417506) (b:=12121439257)
    (l:=72529064990204779075) (r:=72529017828811040000) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right46.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right47.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12089290014/10000000000) (12121439257/10000000000) :=
  (glue (glue step40 (glue step41 step42)) (glue (glue step43 step44) (glue step45 step46)))
end RensLocation.Cover741RightFrom40To47
