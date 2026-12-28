import IntegerRows
namespace RensLocation

lemma combineCert {S L a b p q : ℝ} (hs : 0 < S) (hl : 2*S < 3*L)
    (ha : p = a / S^3) (hb : q ≤ b / S^4)
    (hc : a * (3*L-2*S) + 3*b ≤ 0) :
    p + q / (L/S-2/3) ≤ 0 := by
  have hd : 0 < L/S-2/3 := sub_pos.mpr (by
    rw [lt_div_iff₀ hs]
    linarith only [hl])
  rw [ha, ← le_sub_iff_add_le', zero_sub,div_le_iff₀ hd]
  apply hb.trans
  field_simp
  linarith only [hc]
end RensLocation
