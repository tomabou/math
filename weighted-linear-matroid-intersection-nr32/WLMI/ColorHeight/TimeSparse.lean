import WLMI.ColorHeight.TimeDispatch

/-! # The sparse phase on arbitrary failing as well as successful inputs -/
noncomputable section
namespace WLMI.ThreadBits.Digits.SparseTime
open Model Delay Layer Sparse MM
variable {K : Type} [Field K] [DecidableEq K] {r n l h L T : ℕ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

def base (M : MM.Shapes) (r n : ℕ) :=
  baseFee (outer r) (inner r) + (Delay.small M r n + Delay.big M r n)

def pop (M : MM.Shapes) (h l r n : ℕ) :=
  75+(base M r n+base M r n+6*editFee h l*n+rebuildCost h l n r)

def one (M : MM.Shapes) (h l r n : ℕ) :=
  7+(150+3*editFee h l*r+
    Frames.cost (editFee h l*n) (editFee h l*r) (pop M h l r n) (Layer.limit r n))

def loop (M : MM.Shapes) (h l r n : ℕ) :=
  setupFee h l n r+1+(1+Layer.limit r n*(one M h l r n+3))

def phase (M : MM.Shapes) (h l r n : ℕ) :=
  loop M h l r n+2+(2+(2+(30+n*(100*(h+1)+3))))

omit [Field K] [DecidableEq K] in
theorem dues_bound (M : MM.Shapes) (v : Dict K r n) : dues M v ≤ base M r n := by
  apply Nat.add_le_add_left
  unfold fee
  split_ifs <;> omega

variable (J : Sparse.Kit K r n h l) (M : MM.Shapes)

theorem pop_ticks : Ticks (Sparse.popCode J L T M) (pop M h l r n) := by
  intro x
  have hc := (((moveCode J).meter.seq (commitCode J L T M)).spec x).2
  apply hc.trans
  apply Nat.add_le_add_left
  unfold pivotCost
  apply Nat.add_le_add
  · exact Nat.add_le_add_right (Nat.add_le_add (dues_bound _ _) (dues_bound _ _)) _
  · split <;> omega

theorem dispatch (i : ℕ) (x : Arguments J) (hx : load x.2 ≤ i) :
    ((Sparse.dispatch J L T M).run x).2 ≤
      Frames.cost (editFee h l*n) (editFee h l*r) (pop M h l r n) i ∧
    Again (Frames.limit i) ((Sparse.dispatch J L T M).run x).1 :=
  Frames.dispatch (removeI J) (removeE J) (gotoCode J) (by intros z u; cases u <;> rfl) (missCode J) (skipCode J)
    (extract J) (saved J) (undoCode J L T M) (Frames.undo (pop_ticks J M)) x hx

theorem loop_ticks : Ticks (roundCode J T M) (loop M h l r n) := by
  apply Frames.rounds (Ticks.build (initCode J (Layer.floor r n) T)) _
    (Ticks.pair (Ticks.seq Ticks.atom Ticks.atom) Ticks.atom) (askCode J (Layer.floor r n))
  · intro y
    exact ticket_load _ _ _ _ _
  · intro i hi x hx
    obtain ⟨ht,he⟩ := dispatch (L:=Layer.floor r n) (T:=T) J M i x hx
    exact ⟨ht.trans (Frames.cost_le _ _ _ hi),he⟩
  · intro z
    rw [((initCode J (Layer.floor r n) T).spec z).1]
    rfl

theorem phase_ticks : Ticks (Sparse.phase J T M) (phase M h l r n) :=
  Ticks.option (loop_ticks J M) Ticks.atom (Ticks.seq Ticks.atom (Ticks.build (unpackCode J)))

end WLMI.ThreadBits.Digits.SparseTime
