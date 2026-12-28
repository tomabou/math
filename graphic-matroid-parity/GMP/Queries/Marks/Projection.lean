import GMP.Queries.Marks.Tags

/-!
# Forgetting the occurrence addresses

Ignoring addresses projects the exact set of copies to the multiset
of representatives in the digit lemma. This includes repetitions
within a walk and coincidences between layers.
-/

namespace GMP.Queries.Marks

open Net Keys.Index
open Digit.Dynamic (original expand both)

variable {A R : Type} {M d : ℕ} {u v : Snapshot d A} {s : Network d A}

def values (f : A → List R) (t : Multiset (Row A)) : Multiset R :=
  t.bind fun x => (f x.2 : Multiset R)

theorem values_upper (f : A → List R) (t : Multiset (Head A)) :
    values f (upper t) = expand f t := by
  simp [values,upper,expand,Digit.Dynamic.render,Multiset.bind_map]

theorem values_lower (f : A → List R) (t : Multiset (Pair A)) :
    values f (lower t) = values (both f) t := by
  induction t using Multiset.induction_on with
  | empty => simp [values,lower]
  | cons x s ih =>
    simp only [values,lower,Multiset.add_bind,Multiset.map_cons,Multiset.cons_bind,
      both,← Multiset.coe_add,Multiset.coe_reverse] at ih ⊢
    rw [← ih]
    ac_rfl

theorem values_tagged (f : A → List R) (u : Snapshot d A) :
    values f (tagged d u) = members d f u := by
  induction d generalizing A with
  | zero => simp [values,tagged,members]
  | succ d ih =>
    rw [tagged,members,join,show ∀ x y, values f (x+y) = values f x + values f y from
      fun _ _ => Multiset.add_bind _ _ _,values_upper,values_lower,ih]

theorem projection (d : ℕ) (u : Snapshot d A) :
    (tagged d u).map Prod.snd = members d original u := by
  rw [← values_tagged]
  simp [values,original,Multiset.bind_singleton]

theorem count (d : ℕ) (u : Snapshot d A) :
    (tagged d u).card = (members d original u).card := by
  rw [← projection,Multiset.card_map]

theorem projected {a : A} : a ∈ members d original u ↔ ∃ i, (i,a) ∈ tagged d u := by
  rw [← projection,Multiset.mem_map]
  exact ⟨fun ⟨x,hx,e⟩ => ⟨x.1,e ▸ hx⟩,fun ⟨i,h⟩ => ⟨(i,a),h,rfl⟩⟩

theorem bounded (l : Bounded M d u) (a : Carries M d s u v) : Bounded M d v := by
  induction d generalizing A with
  | zero => trivial
  | succ d ih =>
    rw [Bounded] at l ⊢
    rw [Carries] at a
    refine ⟨?_,ih l.2 a.2⟩
    have h {x y : Multiset (Head A)} {w} (p : Replay (Legal M) x w y) (b : Legal M x) :
        Legal M y := by
      cases p with
      | nil => exact b
      | snoc _ _ _ last => exact last
    exact h a.1.2 l.1

end GMP.Queries.Marks
