import Rank2.Prime.FanTriple

/-! An equivalence class within a pair of labels, and the sites cut off by its boundary. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Fan

variable {V L : Type} {E : V → V → Prop} {B : V → Prop} {f : V → V → L}
    {x y z a b u v w : V}

inductive Walk (E : V → V → Prop) (C : V → Prop) (x : V) : V → Prop where
  | refl : C x → Walk E C x x
  | step {v a w : V} : Walk E C x v → E v a → E w a → C w → Walk E C x w

namespace Walk
variable {C : V → Prop}

theorem last (p : Walk E C x v) : C v := by
  cases p with
  | refl h => exact h
  | step _ _ _ h => exact h

theorem trans (p : Walk E C x v) (q : Walk E C v w) : Walk E C x w := by
  induction q with
  | refl => exact p
  | step _ e e' h ih => exact ih.step e e' h

theorem rev (p : Walk E C x v) : Walk E C v x := by
  induction p with
  | refl h => exact .refl h
  | step q e e' h ih => exact ((Walk.refl h).step e' e q.last).trans ih

end Walk

def Region (E : V → V → Prop) (B : V → Prop) (f : V → V → L) (x y z v : V) :=
  Walk E (Part B f x y z) z v

def Rim (E : V → V → Prop) (B : V → Prop) (f : V → V → L) (x y z a : V) :=
  E x a ∧ E y a ∧ Touch E (Region E B f x y z) a

inductive Away (E : V → V → Prop) (x y : V) (R : V → Prop) : V → Prop where
  | left : Away E x y R x
  | right : Away E x y R y
  | step {v a w : V} : Away E x y R v → E v a → E w a → ¬ R a → Away E x y R w

def Zone (E : V → V → Prop) (B : V → Prop) (f : V → V → L) (x y z v : V) :=
  B v ∧ ¬Away E x y (Rim E B f x y z) v

namespace Pair
variable (h : Pair E B f x y z)
include h

theorem expand (hv : Region E B f x y z v) (e : E v a) (g : E w a)
    (hn : ¬Rim E B f x y z a) : Region E B f x y z w :=
  Walk.step hv e g ((h.channel (Walk.last hv) e g).resolve_left
    (fun hh => hn ⟨hh.1,hh.2,_,hv,e⟩))

theorem disjoint (hw : Away E x y (Rim E B f x y z) w) : ¬ Region E B f x y z w := by
  induction hw with
  | left => exact fun p => (Walk.last p).2.1 rfl
  | right => exact fun p => (Walk.last p).2.2.1 rfl
  | step _ e g hn ih => exact fun p => ih (h.expand p g e hn)

theorem constant (hv : Region E B f x y z v) (hw : Away E x y (Rim E B f x y z) w) :
    f v w = f v x := by
  have p := Walk.last hv
  induction hw with
  | left => rfl
  | right => exact (h.member p).exactly_two.symm
  | step q e g hn ih =>
    exact (h.good.flat p.1 (fun he => h.disjoint q (h.expand hv he e hn)) g e).trans ih

end Pair

end Fan

end Rank2.Prime
