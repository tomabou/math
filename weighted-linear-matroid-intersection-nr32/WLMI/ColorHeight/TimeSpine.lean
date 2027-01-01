import WLMI.ColorHeight.TimeDispatch

/-! # The warm-start phase on arbitrary inputs -/
noncomputable section
namespace WLMI.ThreadBits.Digits.SpineTime
open Model Delay Layer Spine MM
variable {K : Type} [Field K] [DecidableEq K] {r n l h L T : ℕ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

def pop (u h l r n : ℕ) :=
  75+((baseFee (outer n) (inner n) + (inner n*u + outer n*u))+6*headerFee n h+
    (250+light n r h l+buildFee n r h l))

def one (u h l r n : ℕ) :=
  7+(150+2*queryTime n r h l+
    Frames.cost (queryTime n r h l) (queryTime n r h l) (pop u h l r n) (Spine.steps n))

def loop (u h l r n : ℕ) :=
  setupFee n r h l+1+(1+Spine.steps n*(one u h l r n+3))

def phase (u h l r n : ℕ) :=
  loop u h l r n+2+(2+2+(2+headerFee n h))

variable (J : Spine.Kit K n h) (M : Spine.Motor K n r h l)

theorem pop_ticks : Ticks (Spine.popCode J L T M) (pop M.rate h l r n) := by
  intro x
  have hc := (((moveCode J).meter.seq (commitCode J M L T)).spec x).2
  apply hc.trans
  apply Nat.add_le_add_left
  unfold pivotCost due renewPrice
  apply Nat.add_le_add
  · apply Nat.add_le_add_right
    apply Nat.add_le_add_left
    unfold fee
    have := M.small
    have := M.large
    split_ifs <;> omega
  · apply Nat.add_le_add_left
    split <;> omega

theorem dispatch (i : ℕ) (x : Arguments J r l) (hx : load x.2 ≤ i) :
    ((Spine.dispatch J L T M).run x).2 ≤
      Frames.cost (queryTime n r h l) (queryTime n r h l) (pop M.rate h l r n) i ∧
    Again (Frames.limit i) ((Spine.dispatch J L T M).run x).1 :=
  Frames.dispatch (removeI J) (removeE J) (gotoCode J) (by intros z u; cases u <;> rfl)
    (missCode J) (skipCode J) (extract J) (saved J)
    (undoCode J L T M) (Frames.undo (pop_ticks J M)) x hx

theorem loop_ticks : Ticks (roundCode J T M) (loop M.rate h l r n) := by
  apply Frames.rounds (Ticks.build (initCode J (Spine.bound n))) _
    (Ticks.pair (Ticks.seq Ticks.atom Ticks.atom) Ticks.atom) (askCode J (Spine.bound n))
  · intro y
    exact spine_load _ _ _ _ _ _
  · intro i hi x hx
    obtain ⟨ht,he⟩ := dispatch (L:=Spine.bound n) (T:=T) J M i x hx
    exact ⟨ht.trans (Frames.cost_le _ _ _ hi),he⟩
  · intro z
    rw [((initCode J (Spine.bound n)).spec z).1]
    rfl

theorem phase_ticks : Ticks (Spine.phase J T M) (phase M.rate h l r n) :=
  Ticks.option (loop_ticks J M) (Ticks.seq Ticks.atom Ticks.atom)
    (Ticks.seq Ticks.atom (Ticks.build (unpackCode J)))

end WLMI.ThreadBits.Digits.SpineTime
