import GMP.Queries.Bridge.Evacuate

/-!
# The boundary between two successive levels

An open level can expose its entire child input at a checkpoint.
The same graph and its dense prefix can be reused with a different
child handler, for example after opening or closing a child interval.
-/

namespace GMP.Queries.Bridge

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)
open Digit.Dynamic (original expand expand_mem)

variable {A B S T Y : Type} {d c k u : ℕ} {C : Config}
  {v V : Multiset (Edge A B)} {b x : Multiset (Row A)}
  {t : Test d A B Y} {R : Account (Row A) S}
  {rate : ℕ → ℕ} {s : Data d A B S}
  {P : Multiset (Row (A × B))}

theorem input_mem {a : A} :
    a ∈ (input v b).map Prod.snd ↔ (∃ z, (a,z) ∈ expand original v) ∨ a ∈ b.map Prod.snd := by
  simp only [input,Multiset.map_add,Multiset.mem_add,Multiset.map_map,Multiset.mem_map,
    expand_mem,Digit.Dynamic.render,original,List.mem_singleton]
  apply or_congr_left'
  intro _
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r.2.2.2.2,r,hr,rfl⟩
  · rintro ⟨z,r,hr,e⟩
    exact ⟨r,hr,congrArg Prod.fst e.symm⟩

theorem output_mem {a : A} :
    a ∈ (output P b).map Prod.snd ↔
      (∃ z, (a,z) ∈ P.map Prod.snd) ∨ a ∈ b.map Prod.snd := by
  simp only [output,Multiset.map_add,Multiset.mem_add,Multiset.map_map,Multiset.mem_map]
  apply or_congr_left'
  intro _
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r.2.2,r,hr,rfl⟩
  · rintro ⟨z,r,hr,e⟩
    exact ⟨r,hr,congrArg Prod.fst e⟩

def Visible (C : Config) (d : ℕ) (t : Test d A B Y) (f : Pool.Data (Base A B))
    (n : Network d (A × B)) (v : Multiset (Edge A B)) (P : Multiset (Row (A × B))) :=
  Pool.Valid C.M f v ∧ Marks.Coupled C.M C.F C.N C.h d t 0
    (fun (_ : Unit) z => P = z) (n,()) v

def Config.limit (C : Config) (d : ℕ) := C.N*C.F*2^d

variable {f : Pool.Data (Base A B)} {n : Network d (A × B)}

theorem Held.expose (a : Held C d t R b s v k) :
    ∃ P, Visible C d t s.1 s.2.1 v P ∧ R s.2.2 (output P b) k := by
  obtain ⟨p,empty,j,l,g,r⟩ := a
  exact ⟨_,⟨p,empty,j,l,g,rfl⟩,r⟩

theorem Visible.attach {R' : Account (Row A) T} {w : T}
    (a : Visible C d t f n v P) (r : R' w (output P b) k) :
    Held C d t R' b (f,n,w) v k := by
  obtain ⟨q,empty,j,l,g,rfl⟩ := a
  exact ⟨q,empty,j,l,g,r⟩

theorem Visible.inventory (a : Visible C d t f n v P)
    (w : Works (viewTest t) rate) (pos : 0 < C.F) (g : C.Good v) :
    Legal (Marks.capacity C.M d) P ∧ P.card ≤ C.limit d ∧
    ∀ x ∈ P.map Prod.snd, x ∈ expand original v := by
  obtain ⟨_,empty,u,l,s,rfl⟩ := a
  obtain ⟨z,_,a,shape,_⟩ := s.observe w pos g
  have e := Marks.settled a empty
  subst z
  refine ⟨l.legal,?_,?_⟩
  · rw [Marks.count]
    have := (shape.size pos g).1
    rw [Nat.zero_add] at this
    unfold Config.limit
    omega
  · rw [Marks.projection]
    exact (shape.origin pos g).1

theorem Visible.child (a : Visible C d t f n v P)
    (w : Works (viewTest t) rate) (pos : 0 < C.F) (g : C.Good v) (l : Legal C.M b) :
    Legal (C.capacity d) (output P b) ∧ (output P b).card ≤ C.limit d+b.card ∧
    ∀ r ∈ (output P b).map Prod.snd, r ∈ (input v b).map Prod.snd := by
  obtain ⟨x,y,z⟩ := a.inventory w pos g
  refine ⟨output_legal x l,by simpa [output] using Nat.add_le_add_right y b.card,?_⟩
  intro r hr
  apply input_mem.mpr
  exact (output_mem.mp hr).imp_left (fun ⟨i,hi⟩ => ⟨i,z _ hi⟩)

end GMP.Queries.Bridge
