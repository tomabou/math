import WLMI.ProductBits.TraceDescent

/-! # Recorded charges through padding, fixed families and square products -/
noncomputable section
namespace WLMI.ProductBits.Ordinary
open WLMI.Twin (tree)
open WLMI.Height WLMI.PivotBits.TraceCheck
variable {k m n a b c d G u h t q r s R : ℕ}

theorem padded (F : MM.Formula a b c d) (g : MM.Growth a b c d G) (hc : 0<c)
    (h : ℕ) (hm : m≤a^h) (hn : n≤b^h) (hk : k≤c^h)
    (X : Tab ℚ m k) (Y : Tab ℚ k n)
    (hf : Table rational (Matrix.of X) u ∨ Table rational (Matrix.of Y) u) :
    Charged (fee F h u) (MM.padded F g h hm hn hk) X Y := by
  have hd : Table rational (Matrix.of (MM.resize (a^h) (c^h) X)) u ∨
      Table rational (Matrix.of (MM.resize (c^h) (b^h) Y)) u :=
    hf.imp (fun h => h.resize _ _) (fun h => h.resize _ _)
  exact pad hm hn hk (MM.powers F g h) X Y (powers F g hc h _ _ hd)

theorem family (F : MM.Family a b c s) (area : MM.Areas a b c s) (h : ℕ)
    (hm : m ≤ (F.base^a)^h) (hn : n ≤ (F.base^b)^h) (hk : k ≤ (F.base^c)^h)
    (X : Tab ℚ m k) (Y : Tab ℚ k n)
    (hf : Table rational (Matrix.of X) u ∨ Table rational (Matrix.of Y) u) :
    Charged (fee F.rule h u) (F.product area h hm hn hk) X Y :=
  padded F.rule (F.growth area) (Nat.pow_pos (Nat.zero_lt_of_lt F.large)) h hm hn hk X Y hf

theorem family_output (F : MM.Family a b c s) (area : MM.Areas a b c s) (h : ℕ)
    (hm : m ≤ (F.base^a)^h) (hn : n ≤ (F.base^b)^h) (hk : k ≤ (F.base^c)^h)
    {X : Tab ℚ m k} {Y : Tab ℚ k n}
    (hx : Table rational (Matrix.of X) u) (hy : Table rational (Matrix.of Y) u) :
    Charged (fee F.rule h u) (F.product area h hm hn hk) X Y ∧
    Table rational (Matrix.of (((F.product area h hm hn hk).program.run (X,Y)).1))
      (u+u+rational.loss+k) :=
  ⟨family F area h hm hn hk X Y (.inl hx),(Fixed.family F area h hm hn hk hx hy).2⟩

theorem depth_le {p r : ℕ} (hp : 1 < p) : Nat.clog p r ≤ r :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp r))

theorem square_one (F : MM.Square) (hr : 0 < r) (hm : m ≤ r) (hn : n ≤ r) (hk : k ≤ r)
    {A : Tab ℚ m k} {D : Tab ℚ k n}
    (hf : Table rational (Matrix.of A) u ∨ Table rational (Matrix.of D) u) :
    Charged (fee F.rule r u) (MM.square F hr hm hn hk) A D := by
  have hb : 1 < F.base^2 := Nat.one_lt_pow (by decide) F.large
  have h₁ : r ≤ (F.base^2)^(Nat.clog (F.base^2) r) := Nat.le_pow_clog hb _
  have hp := family F ⟨by decide,by decide,by decide⟩ _ (hm.trans h₁)
    (hn.trans h₁) (hk.trans h₁) A D hf
  exact OK.mono hp (fee_mono F.rule (depth_le hb) le_rfl)

theorem square (F : MM.Square) (hr : 0 < r) (hm : m ≤ r) (hn : n ≤ r) (hk : k ≤ r)
    {A : Tab ℚ m k} {D : Tab ℚ k n}
    (ha : Table rational (Matrix.of A) u) (_hd : Table rational (Matrix.of D) u) :
    OK (u+(r+1)*Fixed.rate F.rule*(Fixed.size F.rule+1))
      (tree (MM.square (K:=ℚ) F hr hm hn hk).program)
      (.prod ((tableOf m k).repr A) ((tableOf k n).repr D)) :=
  square_one F hr hm hn hk (.inl ha)

theorem scheme (F : MM.Family a a a (a+a+d)) (ha : 0 < a) (R : ℕ) (hn : 0 < n)
    (hr : n ≤ R) {X Y : Tab ℚ n n}
    (hf : Table rational (Matrix.of X) u ∨ Table rational (Matrix.of Y) u) :
    Charged (fee F.rule n u) ((Gauss.scheme F ha R).products n hn hr) X Y := by
  have hb : 1 < F.base^a := Nat.one_lt_pow ha.ne' F.large
  have h₁ := Nat.le_pow_clog hb n
  have hp := family F ⟨by omega,by omega,by omega⟩ _ h₁ h₁ h₁ X Y hf
  exact OK.mono hp (fee_mono F.rule (depth_le hb) le_rfl)

end WLMI.ProductBits.Ordinary
