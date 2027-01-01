import GeneralMatching.Opening.Reveal
import GeneralMatching.Walk.CloseCode

/-! 親から子へ補正を移す処理を、表の読み書きと実数演算で実装する。 -/
namespace GM.Opening.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm Visit Walk
noncomputable section

abbrev PaintIn := ℕ × ℝ × Cards × ℕ
abbrev RowsIn := PaintIn × Draft

def childRow : Code ℝ (fun x : PaintIn × ℕ × Search.Label =>
    Opening.childRow x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) :=
  let n := arg.fst.fst
  let τ := arg.fst.snd.fst
  let h := arg.fst.snd.snd.fst
  let z := arg.fst.snd.snd.snd
  let j := arg.snd.fst
  let a := (n.pair (h.pair j)).seq Alarm.P.read
  let b := (n.pair (h.pair z)).seq Alarm.P.read
  let v := (τ.pair a).seq Alarm.P.value
  let w := (τ.pair b).seq Alarm.P.offset
  j.pair ((τ.pair (arg.snd.snd.pair (v.pair w))).seq Walk.P.active)

def children : Code ℝ (fun x : PaintIn × Patch =>
    x.2.map (Opening.childRow x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2)) :=
  arg.snd.map ((arg.fst.fst.pair arg.snd).seq childRow)

def rows : Code ℝ (fun x : RowsIn =>
    Opening.rows x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let z := arg.fst.snd.snd.snd
  let i := arg.snd.fst
  let q := (atom .none).pair (arg.snd.snd.fst.unary .some)
  let a := (arg.fst.fst.pair (arg.fst.snd.snd.fst.pair i)).seq Alarm.P.read
  let v := (arg.fst.snd.fst.pair (q.pair a)).seq Walk.P.move
  let l := (arg.fst.pair arg.snd.snd.snd).seq children
  (z.pair ((atom .zero).seq Walk.P.silent)).binary ((i.pair v).binary l .cons) .cons

def table : Code ℝ (fun x : RowsIn =>
    Opening.table x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2) :=
  (arg.fst.fst.pair (arg.fst.snd.snd.fst.pair rows)).seq Walk.P.applyAll

theorem childRow_time (n : ℕ) (τ : ℝ) (h : Cards) (z : ℕ) (x : ℕ × Search.Label) :
    childRow.time ((n,τ,h,z),x) ≤ 302*n+580 := by
  have := Alarm.P.read_time n h x.1
  have := Alarm.P.read_time n h z
  have := Alarm.P.value_time τ (Alarm.read n h x.1)
  have := Alarm.P.offset_time τ (Alarm.read n h z)
  have := Walk.P.active_time τ x.2 (Alarm.value τ (Alarm.read n h x.1))
    (offset τ (Alarm.read n h z))
  unfold childRow; scalar_time; omega

theorem children_time (n : ℕ) (τ : ℝ) (h : Cards) (z : ℕ) (l : Patch) :
    children.time ((n,τ,h,z),l) ≤ (302*n+660)*l.length+20 := by
  unfold children
  apply le_trans (map_le _ _ _ (302*n+600) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro x _; have := childRow_time n τ h z x; scalar_time; omega

theorem rows_time (n : ℕ) (τ : ℝ) (h : Cards) (z i b : ℕ) (l : Patch) :
    rows.time ((n,τ,h,z),i,b,l) ≤ (302*n+660)*l.length+151*n+580 := by
  have := children_time n τ h z l
  have := Alarm.P.read_time n h i
  have := Walk.P.move_time τ (out b) (Alarm.read n h i)
  have := Walk.P.silent_time 0
  unfold rows; scalar_time; unfold out at *; omega

theorem table_time (n : ℕ) (τ : ℝ) (h : Cards) (z : ℕ) (w : Draft) :
    table.time ((n,τ,h,z),w) ≤ (533*n+795)*w.2.2.length+613*n+940 := by
  rcases w with ⟨i,b,l⟩
  have := rows_time n τ h z i b l
  have := Walk.P.applyAll_time n h (Opening.rows n τ h z i b l)
  unfold table; scalar_time
  simp only [Opening.rows,List.length_cons,List.length_map,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
  omega

end
end GM.Opening.P

