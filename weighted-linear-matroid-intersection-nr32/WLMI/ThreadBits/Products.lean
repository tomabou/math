import WLMI.ThreadBits.Descent

/-! # Recorded charges through padding, fixed families and square products -/
noncomputable section
namespace WLMI.ThreadBits.Product
open WLMI.Twin (tree)
open WLMI.Height WLMI.ProductBits
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
variable {k m n a b c d G u h t q r s R : ℕ}

theorem padded (F : MM.Formula a b c d) (g : MM.Growth a b c d G) (hc : 0<c)
    (h : ℕ) (hm : m≤a^h) (hn : n≤b^h) (hk : k≤c^h)
    (X : Tab K m k) (Y : Tab K k n)
    (hf : Table C.g (Matrix.of X) u ∨ Table C.g (Matrix.of Y) u) :
    Charged C (fee C F h u) (MM.padded F g h hm hn hk) X Y := by
  have hd : Table C.g (Matrix.of (MM.resize (a^h) (c^h) X)) u ∨
      Table C.g (Matrix.of (MM.resize (c^h) (b^h) Y)) u :=
    hf.imp (fun h => h.resize _ _) (fun h => h.resize _ _)
  exact pad C hm hn hk (MM.powers F g h) X Y (powers C F g hc h _ _ hd)

theorem family (F : MM.Family a b c s) (area : MM.Areas a b c s) (h : ℕ)
    (hm : m ≤ (F.base^a)^h) (hn : n ≤ (F.base^b)^h) (hk : k ≤ (F.base^c)^h)
    (X : Tab K m k) (Y : Tab K k n)
    (hf : Table C.g (Matrix.of X) u ∨ Table C.g (Matrix.of Y) u) :
    Charged C (fee C F.rule h u) (F.product area h hm hn hk) X Y :=
  padded C F.rule (F.growth area) (Nat.pow_pos (Nat.zero_lt_of_lt F.large)) h hm hn hk X Y hf

theorem square (F : MM.Square) (hr : 0 < r) (hm : m ≤ r) (hn : n ≤ r) (hk : k ≤ r)
    {A : Tab K m k} {D : Tab K k n}
    (hf : Table C.g (Matrix.of A) u ∨ Table C.g (Matrix.of D) u) :
    Charged C (fee C F.rule r u) (MM.square F hr hm hn hk) A D := by
  have hb : 1 < F.base^2 := Nat.one_lt_pow (by decide) F.large
  have h₁ : r ≤ (F.base^2)^(Nat.clog (F.base^2) r) := Nat.le_pow_clog hb _
  have hp := family C F ⟨by decide,by decide,by decide⟩ _ (hm.trans h₁)
    (hn.trans h₁) (hk.trans h₁) A D hf
  exact C.mono hp (fee_mono C F.rule (Ordinary.depth_le hb) le_rfl)

theorem scheme (F : MM.Family a a a (a+a+d)) (ha : 0 < a) (R : ℕ) (hn : 0 < n)
    (hr : n ≤ R) {X Y : Tab K n n}
    (hf : Table C.g (Matrix.of X) u ∨ Table C.g (Matrix.of Y) u) :
    Charged C (fee C F.rule n u) ((Gauss.scheme F ha R).products n hn hr) X Y := by
  have hb : 1 < F.base^a := Nat.one_lt_pow ha.ne' F.large
  have h₁ := Nat.le_pow_clog hb n
  have hp := family C F ⟨by omega,by omega,by omega⟩ _ h₁ h₁ h₁ X Y hf
  exact C.mono hp (fee_mono C F.rule (Ordinary.depth_le hb) le_rfl)

end WLMI.ThreadBits.Product
