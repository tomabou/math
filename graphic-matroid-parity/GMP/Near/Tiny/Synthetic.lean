import GMP.Near.Tiny.Slots

/-!
# Synthetic representatives in rank space

A cell is addressed by four cut slots, possibly the initial
slot. On each axis return the original coordinate at the selected
compressed lower bound. Only cells containing entries require
the synthetic coordinates to pass a semantic test.
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

def unpackFour (p a : ℕ) : Radix.Key :=
  (a%p,a/p%p,a/p/p%p,a/p/p/p%p)

theorem unpack_join {p : ℕ} {r : Radix.Key} (a : r.1 < p) (b : r.2.1 < p)
    (c : r.2.2.1 < p) (d : r.2.2.2 < p) : unpackFour p (join p r) = r := by
  open Micro.Guide in
    simp only [unpackFour,join,code_div _ a,code_div _ b,code_div _ c,code_mod _ a,
      code_mod _ b,code_mod _ c,Nat.mod_eq_of_lt d]

def coordinate (k : ℕ) (x : Slots) (t j : ℕ) :=
  Short.key x.1.2.1.1.2 x.2 t (ordinal k x t j)

def synthetic (k : ℕ) (x : Slots) (a : ℕ) : Radix.Key :=
  let r := unpackFour (unitSize x.1.1) a
  (coordinate k x 0 r.1,coordinate k x 1 r.2.1,
    coordinate k x 2 r.2.2.1,coordinate k x 3 r.2.2.2)

def coordinateFormula (k : ℕ) :
    Formula Bit (fun v : Slots × ℕ × ℕ => coordinate k v.1 v.2.1 v.2.2) := by
  unfold coordinate
  exact (ordinalFormula k).save (Formula.focus
    (h := fun z : (Slots × ℕ × ℕ) × ℕ => ((z.1.1.1.2.1.1.2,z.1.1.2,z.1.2.1),z.2))
    (by certify_cost) Short.readKeyFormula)

abbrev Decomposed := (Slots × ℕ) × Radix.Key

def selectFormula (k t : ℕ) :
    Formula Bit (fun z : Decomposed => coordinate k z.1.1 t (Bins.axis z.2 t)) := by
  let q : Formula Bit (fun z : Decomposed => (t,Bins.axis z.2 t)) := by fixed_formula
  exact q.save (Formula.focus (h := fun z : Decomposed × ℕ × ℕ =>
    (z.1.1.1,z.2)) (by certify_cost) (coordinateFormula k))

def syntheticFormula (k : ℕ) :
    Formula Bit (fun z : Slots × ℕ => synthetic k z.1 z.2) := by
  let c : Formula Bit (fun z : Slots × ℕ => unpackFour (unitSize z.1.1.1) z.2) :=
    by fixed_formula
  let r := (selectFormula k 0).pair ((selectFormula k 1).pair
    ((selectFormula k 2).pair (selectFormula k 3)))
  unfold synthetic
  exact c.save r

theorem unpack_label (r : Task) :
    unpackFour (unitSize r.1) (label r) = (coord r 0,coord r 1,coord r 2,coord r 3) := by
  apply unpack_join
  all_goals exact (choose_spec _ _ _ _).valid

private theorem axis_map (f : ℕ → ℕ → ℕ) (r : Radix.Key) {t : ℕ} (ht : t < 4) :
    Bins.axis (f 0 r.1,f 1 r.2.1,f 2 r.2.2.1,f 3 r.2.2.2) t =
      f t (Bins.axis r t) := by
  interval_cases t <;> rfl

private theorem axis_tuple (f : ℕ → ℕ) {t : ℕ} (ht : t < 4) :
    Bins.axis (f 0,f 1,f 2,f 3) t = f t := by
  interval_cases t <;> rfl

theorem synthetic_read {x : Slots} {t : ℕ} (k : ℕ) (a : ℕ) (ht : t < 4) :
    Bins.axis (synthetic k x a) t =
      coordinate k x t (Bins.axis (unpackFour (unitSize x.1.1) a) t) := by
  unfold synthetic
  exact axis_map (coordinate k x) _ ht

theorem synthetic_axis {x : Slots} {q : Packet} {i t : ℕ} (k : ℕ) (ht : t < 4) :
    let r : Task := (x.1.1,q,i)
    Bins.axis (synthetic k x (label r)) t = coordinate k x t (coord r t) := by
  dsimp only
  rw [synthetic_read _ _ ht,unpack_label (x.1.1,q,i)]
  exact congrArg (coordinate k x t) (axis_tuple (coord (x.1.1,q,i)) ht)

end GMP.Near.Tiny
