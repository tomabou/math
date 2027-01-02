import NR53.GuideFixed
import NR53.SeenFlag

/-! Appending and marking a line use individual operations. Union
traversals are paid once per joined name, including the new ones. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {X : Type} {T U : I → ℝ}
variable {z : I → X} {a : I → ArmIndex} {p : I → Ids} {q : I → Arms} {i j k : I → ℕ}

theorem fixed_pairTape {x y : X → ℕ} (u : Fixed F x) (v : Fixed F y) :
    Fixed F (fun z => pairTape (x z) (y z)) :=
  Tape.fixed_push (Tape.fixed_push Tape.fixed_nil u) v

theorem fixed_recordGrow {w : X → Shelves} {x y i : X → ℕ} (v : Fixed F w)
    (u : Fixed F x) (a : Fixed F y) (b : Fixed F i) :
    Fixed F (fun t => recordGrow (w t) (x t) (y t) (i t)) :=
  fixed_saveSlot v b (fixed_joinEnd (v.snd.snd.get u) a b)

theorem fixed_clearLine {w : X → Mem Bool} {x y : X → ℕ} (v : Fixed F w)
    (u : Fixed F x) (a : Fixed F y) : Fixed F (fun t => clearLine (w t) (x t) (y t)) :=
  (v.put u (.bit false)).put a (.bit false)

theorem paid_bindTo (u : Paid F z a T) (v : Paid F z i T) (w : Paid F z j T)
    (s : Paid F z p T) (h : Budget T) (pos : ∀ t, 1 ≤ (a t).1)
    (vol : ∀ t, ((p t).1:ℝ)*(a t).1 ≤ T t) :
    Paid F z (fun t => bindTo (a t) (i t) (j t) (p t)) T :=
  ((u.snd.fst.pair (u.fst.pair (v.pair s))).seq (Union.paid_many _ _ _ _ h pos vol)).pair
    ((u.snd.snd.fst.pair (v.pair w)).thenFixed
      (Fixed.left.put Fixed.right.fst (Fixed.right.snd.inc (.num 1))) h)

theorem paid_bindFresh (u : Paid F z a T) (v : Paid F z i T) (w : Paid F z j T)
    (r : Paid F z k T) (s : Paid F z p T) (h : Budget T) (pos : ∀ t, 1 ≤ (a t).1)
    (vol : ∀ t, (((p t).1:ℝ)+2)*(a t).1 ≤ T t) :
    Paid F z (fun t => bindFresh (a t) (i t) (j t) (k t) (p t)) T := by
  have l := (s.pair (v.pair w)).thenFixed
    (Tape.fixed_push (Tape.fixed_push Fixed.left Fixed.right.fst) Fixed.right.snd) h
  exact paid_bindTo u v r l h pos (by
    intro t; simp only [Tape.push,Nat.cast_add,Nat.cast_one];ring_nf; have := vol t; linarith)

theorem paid_bindOld (u : Paid F z a T) (v : Paid F z q T) (h : Budget T)
    (pos : ∀ t, 1 ≤ (a t).1) (vol : ∀ t, (((q t).2.2.2.2.1:ℝ)+1)*(a t).1 ≤ T t) :
    Paid F z (fun t => bindOld (a t) (q t)) T := by
  have p := v.thenFixed (Tape.fixed_push Fixed.var.snd.snd.snd.snd Fixed.var.fst) h
  exact ((u.snd.fst.pair (u.fst.pair (v.fst.pair p))).seq
    (Union.paid_many _ _ _ _ h pos (by simpa [Tape.push] using vol))).pair u.snd.snd.fst

end NR53.Ordinary.HI
