import GMP.Near.Tiny.Choose

/-!
# Looking up correction bits by cell number
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

abbrev Task := Shape × Packet × ℕ
def taskSize (x : Task) := radix x.1+x.2.2

def component (d : Shape) (s i t : ℕ) :=
  field (radix d) s (i*5+t)

def color (d : Shape) (s i : ℕ) := component d s i 4

def coord (x : Task) (t : ℕ) :=
  choose x.1 x.2.1.2.1 t (component x.1 x.2.1.1 x.2.2 t)

def join (p : ℕ) (r : Radix.Key) := ((r.2.2.2*p+r.2.2.1)*p+r.2.1)*p+r.1

def label (x : Task) :=
  join (unitSize x.1) (coord x 0,coord x 1,coord x 2,coord x 3)

theorem join_lt {p : ℕ} {r : Radix.Key} (a : r.1 < p) (b : r.2.1 < p)
    (c : r.2.2.1 < p) (d : r.2.2.2 < p) : join p r < p^4 := by
  open Micro.Guide in
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,join] using
      (code_lt a (code_lt b (code_lt c d)))

theorem label_lt (x : Task) : label x < cells x.1 :=
  join_lt (choose_spec _ _ _ _).valid (choose_spec _ _ _ _).valid
    (choose_spec _ _ _ _).valid (choose_spec _ _ _ _).valid

theorem taskPoly : Poly taskSize (fun x => radix x.1) :=
  (Poly.param _).mono fun _ => Nat.le_add_right _ _

theorem indexPoly : Poly taskSize (fun x => x.2.2) :=
  (Poly.param _).mono fun _ => Nat.le_add_left _ _

def componentCode (t : ℕ) :
    Code taskSize (fun x => component x.1 x.2.1.1 x.2.2 t) := by
  let p : Code taskSize (fun x => radix x.1) := Code.fixed _ (by fixed_formula)
  let s : Code taskSize (fun x => x.2.1.1) := Code.fixed _ (by fixed_formula)
  let i : Code taskSize (fun x => x.2.2) := Code.fixed _ (by fixed_formula)
  exact s.digit p ((i.mul (Code.number _ 5)).add (Code.number _ t)) ((indexPoly.times 5).plus t)

end GMP.Near.Tiny
