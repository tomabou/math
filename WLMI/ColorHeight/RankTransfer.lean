import WLMI.ColorHeight.MachineRank
import WLMI.Height.DropWide

/-! # Every rank table returned by grouping has a dimension-only bound

All subsequent rank transfers preserve the same bound, including either
outcome of dense validation, the sparse lift and its zero fallback.
-/
noncomputable section
namespace WLMI.ThreadBits.Ranks
open History BodyHeight WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K]
  {k q n m r t l : ℕ} {p : Price n}

theorem zero : Ranks k (0 : Price n) := fun _ => price_zero k

theorem group (z : Price n) (a : ℝ) (h : n+n ≤ 2^k) : Ranks k (Flag.height z a) := by
  intro i
  have hx : (heads z a i).card ≤ 2^k := by
    apply le_trans (Finset.card_le_univ _)
    simpa [Color,two_mul,mul_two] using h
  have hq : WeightBits.Height ((heads z a i).card : ℚ) k := by
    refine WeightBits.AtDen.height ?_ (d:=1) (by decide) (Nat.two_pow_pos _)
    exact ⟨((heads z a i).card : ℤ),hx,by simp⟩
  simpa [Flag.height] using price_cast hq

theorem note (b : Colors n) (z : Price n) (a : ℝ) (h : n+n ≤ 2^k) :
    Ranks k (Flag.note b z a).2.1 := group z a h

omit [Field K] [DecidableEq K] in
theorem publish (q : ℕ) (x : Ask K n) (y : Layer.Stage K n (n+n)) (h : n+n ≤ 2^k) :
    Ranks k (Flag.publish q x y).2.1 := group _ _ h

omit [Field K] [DecidableEq K] in
theorem give (q : ℕ) (x : Skin.Message K n r l) (z : Copanel.State K n r)
    (h : n+n ≤ 2^k) : Ranks k (Copanel.give q x z).2.1 := group _ _ h

theorem extend (hp : Ranks k p) {w : Wt m}
    (hw : Args (Priced k) (.array (fun i => .real (w i)))) :
    Ranks k (Flag.stretch p w) := by
  rintro ⟨i,b⟩
  unfold Flag.stretch catP
  obtain ⟨jx,rfl⟩ := (slot n m).surjective i
  cases jx with
  | inl i =>
    change costReal (catV _ _ (lo m i)) ≤ 2^k
    rw [cat_first]
    exact hp (i,b)
  | inr j =>
    change costReal (catV _ _ (hi n j)) ≤ 2^k
    rw [cat_last]
    have he := hw.read j.val
    rw [Twin.Value.read,dite_eq_left j.isLt] at he
    exact he.weight (price_zero k)

theorem dense {d : Memo n} (hd : Ranks k d.2.1)
    (A : Family K (n+m)) (w : Wt (n+m)) (h : Colors (n+m)) (a e : ℝ) (x : Flag.Vec K m) :
    Ranks k (Height.Local.note A d w h a e x).2.1 := by
  classical
  rw [Height.Local.note_eq]
  split
  · exact hd.extend (hd.rates (Flag.frame A d.1 x))
  · exact zero

theorem dReply {z : Written K n m l} (hz : Ranks k z.2.2.1)
    (q e : ℕ) (v : Flag.Vec (Word l) m) : Ranks k (Height.Local.dReply q e z v).2.1 :=
  dense hz _ _ _ _ _ _

theorem rise {d : Memo n} (hd : Ranks k d.2.1) (L : Skin.Lens K (n+m) r t)
    (i : Fin (n+m)) (A : Skin.Pack K (n+m) r) (w : Wt (n+m)) (h : Colors (n+m))
    (a e : ℝ) (x : Flag.Vec K m) : Ranks k (Skin.rise L i A d w h a e x).2.1 :=
  hd.extend (hd.see L (Skin.plan i A d.1 x))

theorem answer {z : Skin.Written K n m r l} (hz : Ranks k z.2.2.1)
    (T : Skin.Kit K (n+m) r t) (i : Fin (n+m)) (q e : ℕ) (v : Flag.Vec (Word l) m) :
    Ranks k (Skin.answer T i q e z v).2.2.1 :=
  rise hz T.lens i _ _ _ _ _ _

omit [Field K] [DecidableEq K] in
theorem saved (z : Skin.Message K n r l) (y : Option (Skin.Cut K n r))
    (hy : ∀ u, y = some u → Ranks k u.2.1) : Ranks k (Height.Local.saved (z,y)).2.1 := by
  cases y with
  | none => exact zero
  | some u => exact hy u rfl

end WLMI.ThreadBits.Ranks
