import NR53.ArrivalSort

/-! Only individual identifiers, scalar timestamps and Boolean
flags are inspected. The cost includes every comparison. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
variable {F : Type} [Field F] [DecidableEq F]

theorem fixed_home {X : Type} {a : X → ArmIndex} {i : X → ℕ}
    (u : Fixed F a) (v : Fixed F i) : Fixed F (fun x => homeSeat (a x) (i x)) :=
  u.snd.snd.snd.get (Union.fixed_read u.snd.snd.fst v)

theorem fixed_drops {X : Type} {j i : X → ℕ} (u : Fixed F j) (v : Fixed F i) :
    Fixed F (fun x => drops (j x) (i x)) := u.eq (v.inc (.num 1))

theorem fixed_ahead {X : Type} {a : X → ArmIndex} {j i k : X → ℕ}
    (u : Fixed F a) (d : Fixed F j) (v : Fixed F i) (w : Fixed F k) :
    Fixed F (fun x => ahead (a x) (j x) (i x) (k x)) := by
  have h := fixed_home u v
  have l := fixed_home u w
  exact (fixed_earlier l h).either
    (((fixed_earlier h l).neg.both (fixed_drops d v)).both (fixed_drops d w).neg)

def arrange (a : ArmIndex) (j : ℕ) (p : Ids) := Tape.order (ahead a j) p

theorem paid_arrange {I : Type*} {T U : I → ℝ} (a : I → ArmIndex) (j : I → ℕ) (p : I → Ids)
    (h : Budget T) (u : Budget U) (size : ∀ i, ((p i).1 : ℝ) ≤ U i)
    (vol : ∀ i, ((p i).1 : ℝ)*U i ≤ T i) :
    Paid F (fun i => (a i,j i,p i)) (fun i => arrange (a i) (j i) (p i)) T :=
  Tape.paid_order (f := fun x : ArmIndex × ℕ × Ids => ahead x.1 x.2.1) h u size
    Paid.input.snd.snd vol (fixed_ahead Fixed.left.fst Fixed.left.snd.fst
      Fixed.right.fst Fixed.right.snd)

end NR53.Ordinary.HI
