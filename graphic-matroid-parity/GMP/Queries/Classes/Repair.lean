import GMP.Queries.Classes.Array

/-!
# Replacing a single pairing without changing the color

Erase its old registrations while they are still addressable,
overwrite one array cell, and insert the new registrations.
-/

namespace GMP.Queries.Classes

open GMP.Cost GMP.Structures.Mutations Keys.Index
open Anchor (Item)
open Keys (Bit)

variable {R S : Type} {b n c k : ℕ} {p : Handler (Row (Item R)) S}
  {A : Account (Row (Item R)) S} {a : Array (Duo R)} {r : R} {d : Duo R}
  {s : Store R S} {x : Row ℕ} {v : Multiset (Row ℕ)}

def change (r : R) (p : Handler (Row (Item R)) S) (z : Store R S × Row ℕ × Duo R) :=
  Cost.bind (frame (edit r p) (z.2,z.1,false,z.2.1)) fun w =>
  Cost.bind (frame (fun t : (ℕ × Duo R) × Array (Duo R) => Cost.write t.2 t.1.1 t.1.2)
    ((w.1.1,w.2.1.1,w.2.2),(w.1.1.1,w.1.2),w.2.1.2)) fun y =>
  edit r p (((y.1.2.1,y.2),y.1.2.2),true,y.1.1)

theorem change_checked (e : Scalar Bit R) (h : Checked Bit p) (r : R) :
    Checked Bit (change r p) := by
  certify_cost [edit_checked e h r]

theorem untouched (b : ℕ) (r : R) (a : Array (Duo R)) (d : Duo R)
    (l : Legal n (x ::ₘ v)) :
    stock b (table r (a.setIfInBounds x.1 d)) v = stock b (table r a) v := by
  have h := l.distinct
  rw [Multiset.map_cons,Multiset.nodup_cons] at h
  apply stock_congr
  intro y hy
  have ne : x.1 ≠ y.1 := fun e => h.1 (Multiset.mem_map.mpr ⟨y,hy,e.symm⟩)
  unfold table Array.setIfInBounds
  split <;> simp [ne]

def repairCost (b c : ℕ) := cost b c+cost b c+3

theorem change_spec (h : Funded p (Legal (n*(2*b))) A c)
    (e : holds r b a A s (x ::ₘ v) k) (l : Legal n (x ::ₘ v)) (d : Duo R) :
    let t := change r p (s,x,d)
    ∃ j, holds r b (a.setIfInBounds x.1 d) A t.1 (x ::ₘ v) j ∧ t.2+j ≤ repairCost b c+k := by
  have lv := l.shrink (Multiset.le_cons_self _ _)
  obtain ⟨i,cleared,fee⟩ := (edit_funded h r a).change e l lv (c := (false,x)) rfl
  let u := edit r p (s,false,x)
  have eq : u.1.1 = (b,a) := cleared.1
  let a' := a.setIfInBounds x.1 d
  have now : holds r b a' A ((b,a'),u.1.2) v i := by
    refine ⟨rfl,?_⟩
    change A u.1.2 (stock b (table r a') v) i
    rw [show stock b (table r a') v = _ from untouched b r a d l]
    exact cleared.2
  obtain ⟨j,endState,pay⟩ := (edit_funded h r a').change now lv l (c := (true,x)) rfl
  change (edit r p (s,false,x)).1.1 = _ at eq
  simp only [change,frame,Cost.bind,Cost.write,eq]
  exact ⟨j,endState,by unfold a' u at pay; unfold repairCost; omega⟩

end GMP.Queries.Classes
