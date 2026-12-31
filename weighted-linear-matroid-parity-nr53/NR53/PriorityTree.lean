import NR53.Priority
import NR53.FixedLogic

/-! The scalar-key scan is part of every leaf computation. -/
set_option autoImplicit false
namespace NR53.Elim.Priced
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s : ℝ}

abbrev Data (F : Type) := Args F × Mem ℤ

theorem paid_leaf (w t : I → ℕ) (X : I → Grid F) (v : I → Mem ℤ)
    (ht : ∀ i, 0 < t i) (hw : ∀ i, w i ≤ t i) (hs : 2 ≤ s) :
    Paid F (fun i => ((((1:ℕ),w i,t i),X i),v i))
      (fun i => oneRow (v i) (w i) (t i) (X i)) (fun i => wideTime s 1 (t i)) := by
  let a := fun i => ((((1:ℕ),w i,t i),X i),v i)
  let T := fun i => wideTime s 1 (t i)
  have h : Budget T := wide_budget (n := fun _ => 1) (fun _ => by decide) ht hs
  have z := Fixed.var (F := F) (X := Data F)
  have r := Fixed.var (F := F) (X := Data F × ℕ)
  have testOk := (((r.fst.fst.snd.get (.num 0)).get r.snd).isZero).neg
  have peak := z.fst.fst.snd.fst.argmax testOk (r.fst.snd.get r.snd) a h (fun i =>
      (Nat.cast_le.mpr (hw i)).trans (wide_box (by decide : 0 < 1) (ht i) hs).2.1)
  have k : Paid F a (fun i => find (v i) (w i) (X i 0)) T :=
    (Paid.input.pair peak).thenFixed
      (Fixed.branch testOk r.snd r.fst.fst.fst.snd.fst) h
  have u := Fixed.var (F := F) (X := ((Data F × ℕ) × ℕ) × ℕ)
  have y := u.fst.fst
  have g := y.fst.fst.snd.get (.num 0)
  have cell := Fixed.by_test (y.snd.lt y.fst.fst.fst.snd.fst)
    ((g.get u.snd).div (g.get y.snd)) (g.get u.snd)
  have copy := Fixed.payRect (.num 1) r.fst.fst.fst.snd.snd cell
    (fun i => (a i,find (v i) (w i) (X i 0))) h
    (fun i => wide_box (by decide : 0 < 1) (ht i) hs)
  exact (k.thenFixed Fixed.var.empty h).pair ((Paid.input.pair k).seq copy)

/-! The weight array is passed by handle to each child. All internal
matrix operations use the P.2 programs on their own computed inputs. -/
section

structure Node (F : Type) extends Instance F where
  v : Mem ℤ

namespace Node
variable (x : Node F)
def input : Data F := (x.arg,x.v)
def answer := solve x.v x.w x.t x.d x.X
def lo : Node F := ⟨x.left,x.v⟩
def hi : Node F :=
  ⟨x.sub (reduce x.half x.w x.t (lower x.half x.t x.X) x.lo.answer),x.v⟩

theorem at_zero (h : x.d = 0) : x.answer = oneRow x.v x.w x.t x.X := by
  simp only [answer,h,solve]

theorem at_node (h : 0 < x.d) :
    x.answer = unite x.half x.w x.t x.lo.answer x.hi.answer := by
  unfold answer
  conv_lhs => rw [← Nat.sub_add_cancel h,solve]
  rfl

abbrev Internal (F : Type) := {x : Node F // 0 < x.d}

omit [Field F] [DecidableEq F] in
theorem budget (hs : 2 ≤ s) :
    Budget (fun x : Node F => x.time s) := fun x => Instance.time_budget hs x.toInstance

theorem first_call (hs : 2 ≤ s) :
    Paid F (fun x : Internal F => x.val.input)
      (fun x => x.val.lo.input) (fun x => x.val.time s) := by
  have u := Paid.input (F := F) (a := fun x : Internal F => x.val.input)
    (T := fun x => x.val.time s)
  exact (u.fst.seq ((Instance.first_call hs).pull
    (fun x : Internal F => ⟨x.val.toInstance,x.property⟩))).pair u.snd

theorem second_call (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 ≤ s) :
    Paid F (fun x : Internal F => (x.val.input,x.val.lo.answer))
      (fun x => x.val.hi.input) (fun x => x.val.time s) := by
  have a := Paid.input (F := F) (a := fun x : Internal F => (x.val.input,x.val.lo.answer))
    (T := fun x => x.val.time s)
  apply Paid.pair _ a.fst.snd
  apply ((a.fst.seq (first_call hs)).fst.pair a.snd).seq
  have h := paid_bottom P hs (fun x : Internal F => x.val.half) (fun x => x.val.w)
    (fun x => x.val.t) (fun x => x.val.X) (fun x => x.val.lo.answer)
    (fun x => x.val.hpos) (fun x => x.val.half_le.trans x.val.fit)
  exact h.mono (fun x => wide_mono x.val.half_le hs)

theorem last_call (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 ≤ s) :
    Paid F (fun x : Internal F => ((x.val.input,x.val.lo.answer),x.val.hi.answer))
      (fun x => x.val.answer) (fun x => x.val.time s) := by
  have a := Paid.input (F := F)
    (a := fun x : Internal F => ((x.val.input,x.val.lo.answer),x.val.hi.answer))
    (T := fun x => x.val.time s)
  have prep := (((a.fst.fst.seq (first_call hs)).fst.fst).pair a.fst.snd).pair a.snd
  apply prep.seq
  have h := paid_unite P hs (fun x : Internal F => x.val.half) (fun x => x.val.w)
    (fun x => x.val.t) (fun x => x.val.lo.answer) (fun x => x.val.hi.answer)
    (fun x => x.val.hpos) (fun x => (x.val.twice x.property).symm.le.trans x.val.fit)
  exact (h.mono (U := fun x => x.val.time s) (fun x => by
    rw [← x.val.twice x.property]; exact le_rfl)).congr
      (fun x => (x.val.at_node x.property).symm)

end Node

end

end NR53.Elim.Priced
