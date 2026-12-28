import GMP.Queries.Bridge.Sweep
import GMP.Queries.Ordered.Inspect

/-!
# Processing one threshold

A row can have many entries in the directory. The non-separation
property applies to every pair of entries whose slots survived,
including two different entries of the same row.
-/

namespace GMP.Queries.Bridge

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)
open Ordered (Table record value count bits start length name Request)

variable {A B S Y : Type} {d c k u : ℕ} {C : Config}
  {V W : Multiset (Edge A B)} {x : Multiset (Row A)}
  {t : Test d A B Y} {rate : ℕ → ℕ} {s : Data d A B S}
  {R : Account (Row A) S} {p : Handler (Row A) S}
  {a b H q : ℕ} {f : Table}

def trimmed (f : Table) (a b H q : ℕ) (V : Multiset (Edge A B)) :=
  remaining f (start f a b H q) V (length f a b H q)

def trim {T : Type} (act : T × ℕ → Run T) (z : (Table × Request) × T) :=
  Cost.bind (frame Ordered.inspect (z.2,z.1)) fun r =>
  let g := frame (sweep act) (r.2.1.2,(r.2.2.2,r.2.1.1),r.1)
  (((g.1.2.1.2,g.1.1),g.1.2.2),g.2)

theorem trim_checked {T : Type} {act : T × ℕ → Run T} (h : Checked Bit act) :
    Checked Bit (trim act) := by certify_cost [Ordered.inspect_checked,sweep_checked h]

theorem trimmed_le : trimmed f a b H q V ≤ V := remaining_le _ _ _

theorem trim_spec (w : Works (viewTest t) rate) (pos : 0 < C.F) (z : A × B)
    (h : Funded p (Legal (C.capacity d)) R c) (ok : C.Good V)
    (active : Live C d t V u R s x k) (l : Legal C.M x) (g : Ordered.Valid f)
    (slots : ∀ i < count f, (record f i).2 < C.M) (a b H q : ℕ) :
    let r := trim (evacuate d t z p) ((f,a,b,H,q),s)
    r.1.1 = (f,a,b,H,q) ∧ ∃ i, Live C d t (trimmed f a b H q V) u R r.1.2 x i ∧
      r.2+i ≤ Ordered.priceInspect (bits f)+2+
        length f a b H q*(debit d (rate C.h) c u+9)+k := by
  obtain ⟨e,val,tm⟩ := g.inspect a b H q
  have range (i) (hi : i < length f a b H q) :
      start f a b H q + i < count f :=
    Ordered.Visited.small (a := a) (b := b) (H := H) (q := q) ⟨i,hi,rfl⟩ g
  obtain ⟨back,j,ready,time⟩ := sweep_spec w pos z h ok active l f (start f a b H q)
    (length f a b H q) (fun i hi => slots _ (range i hi))
  simp only [trim,Cost.bind,frame,e,val,back]
  exact ⟨True.intro,j,ready,by omega⟩

def Present (f : Table) (V : Multiset (Edge A B)) (i : ℕ) :=
  i < count f ∧ (record f i).2 ∈ V.map Prod.fst

theorem Present.avoid {i : ℕ} (m : Present f W i) (sub : W ≤ trimmed f a b H q V) :
    ¬Ordered.Visited f a b H q i := by
  obtain ⟨r,h,e⟩ := Multiset.mem_map.mp m.2
  rintro ⟨j,k,rfl⟩
  exact remaining_avoids (Multiset.mem_of_le sub h) j k e

theorem aligned {i j : ℕ} (g : Ordered.Valid f) (sub : W ≤ trimmed f a b H q V)
    (hi : Present f W i) (hj : Present f W j) (li : a ≤ value f i) (ri : value f i < b)
    (lj : a ≤ value f j) (rj : value f j < b)
    (same : name f a b H (value f i) = name f a b H (value f j)) :
    value f i < q ↔ value f j < q := by
  constructor
  · intro l
    by_contra! r
    exact hi.avoid sub (Ordered.cover_block g hi.1 hj.1 li l r rj same).1
  · intro l
    by_contra! r
    exact hj.avoid sub (Ordered.cover_block g hj.1 hi.1 lj l r ri same.symm).1

end GMP.Queries.Bridge
