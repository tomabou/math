import GeneralMatching.Walk.Enter

/-! ラベルの更新を個々の読み書きと実数の算術に分解する。 -/
namespace GM.Walk.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm Visit
noncomputable section

def applyAll : Code ℝ (fun x : ℕ × Cards × Writes => Walk.applyAll x.1 x.2.1 x.2.2) :=
  scan arg.snd.snd arg.snd.fst ((arg.fst.fst.pair arg.snd).seq Trie.P.store)
def active : Code ℝ (fun x : ℝ × Search.Label × ℝ × ℝ =>
    Walk.active x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let q := arg.snd.fst.unary .some
  let u := (arg.fst.pair q).seq Alarm.P.speed
  q.pair ((arg.snd.snd.fst.binary u .minus).pair (arg.snd.snd.snd.binary u .minus))
def silent : Code ℝ Walk.silent := (atom .none).pair (arg.pair (atom .zero))
def move : Code ℝ (fun x : ℝ × Search.Label × Card => Walk.move x.1 x.2.1 x.2.2) :=
  let u := arg.fst.pair arg.snd.snd
  (arg.fst.pair (arg.snd.fst.pair ((u.seq Alarm.P.value).pair (u.seq Alarm.P.offset)))).seq active

theorem applyAll_time (n : ℕ) (h : Cards) (l : Writes) :
    applyAll.time (n,h,l) ≤ (231*n+135)*l.length+20 := by
  unfold applyAll
  apply le_trans (scan_le _ _ _ _ (231*n+125) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · rintro ⟨i,v⟩ _ t; have := Trie.P.store_time n t i v; scalar_time; omega

theorem active_time (τ : ℝ) (s : Search.Label) (v a : ℝ) :
    active.time (τ,s,v,a) ≤ 165 := by
  have := Alarm.P.speed_time τ (some s)
  unfold active; scalar_time; omega

theorem silent_time (v : ℝ) : silent.time v ≤ 6 := by unfold silent; scalar_time; omega

theorem move_time (τ : ℝ) (s : Search.Label) (h : Card) :
    move.time (τ,s,h) ≤ 360 := by
  have := Alarm.P.value_time τ h
  have := Alarm.P.offset_time τ h
  have := active_time τ s (Alarm.value τ h) (Alarm.offset τ h)
  unfold move; scalar_time; omega

abbrev Enter := (ℕ × State) × (ℕ × ℕ) × ℕ × ℕ
abbrev PairIn := (ℕ × ℝ × Cards) × (ℕ × ℕ) × ℕ × ℕ

def enterRows : Code ℝ (fun x : PairIn => Walk.enterRows x.1.1 x.1.2.1 x.1.2.2
    x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) :=
  let i := arg.snd.fst.fst
  let j := arg.snd.fst.snd
  let s := (arg.snd.snd.fst.unary .some).pair (arg.snd.snd.snd.unary .some)
  let r := (atom .none).pair (i.unary .some)
  let a := (arg.fst.fst.pair (arg.fst.snd.snd.pair i)).seq Alarm.P.read
  let b := (arg.fst.fst.pair (arg.fst.snd.snd.pair j)).seq Alarm.P.read
  let x := (arg.fst.snd.fst.pair (s.pair a)).seq move
  let y := (arg.fst.snd.fst.pair (r.pair b)).seq move
  (i.pair x).binary ((j.pair y).binary (atom .nil) .cons) .cons

def enterTable : Code ℝ (fun x : PairIn => Walk.enterTable x.1.1 x.1.2.1 x.1.2.2
    x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) :=
  (arg.fst.fst.pair (arg.fst.snd.snd.pair enterRows)).seq applyAll

def enter : Code ℝ (fun x : Enter => Walk.enter x.1.1 x.1.2
    x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) :=
  let a := arg.fst.snd
  let b := a.fst.snd
  let j := arg.snd.fst.snd.binary (atom .nil) .cons
  let l := arg.snd.fst.fst.binary j .cons
  let h := ((arg.fst.fst.pair (a.fst.fst.pair b.snd.fst)).pair arg.snd).seq enterTable
  let d := b.fst.pair (h.pair b.snd.snd)
  (d.pair (a.snd.fst.snd.fst.pair a.snd.snd)).pair (l.pair (b.snd.snd.pair j))

theorem enterRows_time (n : ℕ) (τ : ℝ) (h : Cards) (i j e f : ℕ) :
    enterRows.time ((n,τ,h),(i,j),e,f) ≤ 302*n+990 := by
  have := Alarm.P.read_time n h i
  have := Alarm.P.read_time n h j
  have := move_time τ (Search.fork e f) (Alarm.read n h i)
  have := move_time τ (out i) (Alarm.read n h j)
  unfold enterRows; scalar_time; unfold Search.fork out at *; omega

theorem enterTable_time (n : ℕ) (τ : ℝ) (h : Cards) (i j e f : ℕ) :
    enterTable.time ((n,τ,h),(i,j),e,f) ≤ 764*n+1350 := by
  have := enterRows_time n τ h i j e f
  have a := applyAll_time n h (Walk.enterRows n τ h i j e f)
  rw [show (Walk.enterRows n τ h i j e f).length = 2 by rfl] at a
  unfold enterTable; scalar_time; omega

theorem enter_time (n : ℕ) (X : State) (i j e f : ℕ) :
    enter.time ((n,X),(i,j),e,f) ≤ 764*n+1550 := by
  have := enterTable_time n X.1.1 X.1.2.2.1 i j e f
  unfold enter; scalar_time; omega

end
end GM.Walk.P

