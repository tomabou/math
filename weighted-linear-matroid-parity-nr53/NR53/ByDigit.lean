import NR53.DigitInput

/-! W.0, W.10. Backward reduction of the target to one uniform
initialization, one uniform digit procedure and its final guarantee.
All remaining control and arithmetic are implemented here. -/
set_option autoImplicit false
namespace NR53.Phase
variable {F S : Type} [Field F] [DecidableEq F] {ε : ℝ} {d : ℕ}

theorem fixed_view : Fixed F (fun x : Bundle F × ℕ => view x.1 x.2) := by
  have u := Fixed.var (F := F) (X := Bundle F × ℕ)
  have b := u.fst
  have data := b.fst.fst
  exact data.fst.pair (data.snd.fst.pair (b.snd.get (b.fst.snd.dec u.snd)))

abbrev Pass (F : Type) := Tick (count (F := F))

end NR53.Phase
