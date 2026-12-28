import GMP.Queries.Anchor.Compress

/-!
# Replacing sparse vertex addresses by dense ordinals

All other fields survive verbatim, including the input row slot.
The dictionary itself can be dropped once the names are computed.
-/

namespace GMP.Queries.Anchor

open GMP.Cost GMP.Structures.Generation Keys.Index
open Keys (Bit)
open Ordered (Dense Table Correct number alphabet bits)

variable {A : Type} {d M : ℕ} {v : Multiset (Edge A d)} {s : Dense}
  {E : Bridge.Config} {t : Table}

def rename (t : Table) (r : Edge A d) : Edge A d :=
  (r.1,number t r.2.1,number t r.2.2.1,r.2.2.2)

def substitute : WithState Dense (Edge A d) (Edge A d) :=
  fun s =>
  Cost.bind (frame Ordered.lookup (s.2,s.1,s.2.2.1)) fun l =>
  let r := frame Ordered.lookup ((l.1,l.2.2),l.2.1.1,l.1.2.2.1)
  ((r.1.2.1.1,r.1.1.1.1,r.1.1.2,r.1.2.2,r.1.1.1.2.2.2),r.2)

theorem substitute_checked (a : Scalar Bit A) (d : ℕ) :
    Checked Bit (substitute (A := A) (d := d)) := by certify_cost [Ordered.lookup_checked]

theorem substitute_spec (a : Correct s) (v : Multiset (Edge A d)) :
    Mapped substitute s v (rename s.1) (15+38*bits s.1) := by
  intro r _
  obtain ⟨e,l⟩ := a.lookup r.2.1
  obtain ⟨f,b⟩ := a.lookup r.2.2.1
  simp only [substitute,frame,Cost.bind,e,f]
  exact ⟨rfl,by omega⟩

theorem terminal_mem {x : Edge A d} (m : x ∈ v) (b : Bool) : terminal x b ∈ ends v :=
  mem_ends.mpr ⟨x,m,b,rfl⟩

theorem rename_good (a : Ordered.Valid t) (e : alphabet t = ends v)
    (l : Legal E.M v) (cover : (ends v).card ≤ E.N) : E.Good (v.map (rename t)) := by
  have small (i : ℕ) (hi : i ∈ ends v) : number t i < E.N :=
    (a.below (e.symm ▸ hi)).trans_le (e.symm ▸ cover)
  constructor
  · rw [Multiset.map_map]
    exact l.distinct
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hx
    refine ⟨l.good u hu,small _ (terminal_mem hu false),small _ (terminal_mem hu true),?_,?_⟩
    · exact le_rfl
    · simp [Nat.mod_one]

theorem label_legal {x : Multiset (Entry A d)} {p : Directory} {L H K : ℕ}
    (l : Legal M x) : Legal M (x.map (label p L H K)) := by
  constructor
  · rw [Multiset.map_map]; exact l.distinct
  · intro r h
    obtain ⟨j,m,rfl⟩ := Multiset.mem_map.mp h
    exact l.good _ m

def graph (p : Directory) (t : Table) (L H K : ℕ) (x : Multiset (Entry A d)) :=
  (x.map (label p L H K)).map (rename t)

theorem transfer (p : Directory) (t : Table) (L H K : ℕ) (x : Multiset (Entry A d)) :
    Bridge.input (graph p t L H K x) 0 = x.map strip := by
  simp only [Bridge.input,graph,Multiset.map_map,add_zero]
  rfl

end GMP.Queries.Anchor
