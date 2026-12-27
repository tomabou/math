import WLMI.SetupHeight.Screen

/-! # The three proposed answers and their common verification procedure -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace WLMI.Setup
open Twin History WeightBits LV WLMI.Uniform WLMI.Flag Border
variable {k r n l b t d u v : ℕ}
  {E : Gauss.Rect ℚ r r u} {P : MM.Product ℚ r (Dummy.size r n) r v}
  {F : Book r (Dummy.size r n) l b t} {Q : MM.Square} {hd : d.Prime}

abbrev mixLink (r n : ℕ) : Link (WLMI.Uniform.Coins r n) (WLMI.Uniform.Coins r n) :=
  vec (Fin (r*n+r*n)) same

structure Methods (k : ℕ) (F : Book r (Dummy.size r n) l b t) (Q : MM.Square)
    (hd : d.Prime) (z : Full ℚ r n) : Prop where
  radix : ∀ a, Limited k (Skin.Final.quota r n l (Scalar.rate Q l) t)
    (byRadix F) (.prod (inputValue z) ((same (A:=Unit)).repr a))
  mix : ∀ a, Limited k (Skin.Final.quota r n l (Scalar.rate Q l) t)
    (byMix F) (.prod (inputValue z) ((mixLink r (Dummy.size r n)).repr a))
  roll : ∀ a, Limited k (Skin.Final.quota r n l (Scalar.rate Q l) t)
    (rollTrial F Q hd.pos) (.prod (inputValue z) ((rollRel d).repr a))

theorem Methods.checked {z : Full ℚ r n} (h : Methods k F Q hd z) (hr : 0 < r)
    (ha : ReviewSites k E P z.1) (hb : ReviewSites k E P z.2.1) :
    SafeShape k (code (single E P F Q hr hd)) (inputValue z) := by
  apply safe_merge
  · exact safe_screen hr z same _ _ .empty
      (Twin.Proofs.WLMI.Uniform.byRadix (base (@Eq ℚ)) F) ha hb h.radix
  apply safe_merge
  · exact safe_screen hr z (mixLink r _) _ _ (Twin.Proofs.WLMI.Uniform.mixTape r _)
      (Twin.Proofs.WLMI.Uniform.byMix (base (@Eq ℚ)) F) ha hb h.mix
  exact safe_screen hr z (rollRel d) _ _ (Twin.Proofs.WLMI.LV.bits (3*d) d)
    (Twin.Proofs.WLMI.Uniform.rollTrial (base (@Eq ℚ)) F Q hd.pos) ha hb h.roll

end WLMI.Setup
