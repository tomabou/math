import GMP.Queries.Posts.Ask

/-!
# Probing the ordinary and private rows

For a given level the two subdirectories are consecutive. All
exclusions are applied in the same state, including negative
queries on both channels.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes
open GMP.Structures.Mutations

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

abbrev Marks (R : Type) := Bool → R → Bit

def block (q : Request) (b : Bool) : ℕ := 2*q.1.1 + b.toNat

def hunt (f : System R Y) (r : R) (z : State f × Request) :
    Run (State f × Maybe R) :=
  Cost.bind (Cost.mul 2 z.2.1.1) fun i =>
  Cost.bind (Cost.add i 1) fun j =>
  Cost.bind (frame (ask f r) ((z.2,j),z.1,z.2,i)) fun p =>
  Cost.bind (frame (ask f r) (p.2.2,p.2.1,p.1)) fun w =>
  branch (ret w.1.1) (fun _ => ret (w.2.1,w.1)) (fun _ => ret w.2)

theorem hunt_checked (f : System R Y) (r : R) (e : Scalar Bit R) :
    Checked Bit (hunt f r) := by certify_cost [ask_checked f r e]

structure Requests (x : Date π) (u : Front (Fin n)) (y : Y) (a : ArrayOf R)
    (q : Request) (g : Marks R) : Prop where
  post : ∀ b, Posted x u y a q (block q b) (g b)

def Sought (t : Table R) (u : Front (Fin n)) (q : Request) (g : Marks R) (r : R) :=
  ∃ i, Permitted u q.2.2 i ∧ ∃ b, HoldsRow t (block q b) i r ∧ g b r ≠ 0

theorem sought_iff {t : Table R} {q : Request} {g : Marks R} {r : R} :
    (Found t u (block q false) q.2.2 (g false) r ∨
     Found t u (block q true) q.2.2 (g true) r) ↔ Sought t u q g r := by
  constructor
  · rintro (⟨i,p,h⟩|⟨i,p,h⟩)
    · exact ⟨i,p,false,h⟩
    · exact ⟨i,p,true,h⟩
  · rintro ⟨i,p,b,h⟩
    cases b
    · exact .inl ⟨i,p,h⟩
    · exact .inr ⟨i,p,h⟩

def Plan.hunt (π : Plan f n) := 2*π.find+8

theorem Holds.hunt (h : Holds x u s y a φ k) {q : Request} {g : Marks R}
    (posted : Requests x u y a q g) :
    let z := Posts.hunt f π.r (s,q)
    z.1.1 = s ∧ Located (Sought (Classes.table π.r a) u q g) z.1.2 ∧ z.2 ≤ π.hunt := by
  obtain ⟨a₀,w₀,c₀⟩ := h.ask (posted.post false)
  obtain ⟨a₁,w₁,c₁⟩ := h.ask (posted.post true)
  simp only [block,Bool.toNat_false,Bool.toNat_true,Nat.add_zero] at *
  have t := (w₀.combine w₁).congr fun _ => sought_iff
  simp only [Posts.hunt,Cost.bind,Cost.mul,Cost.add,frame,branch,ret,a₀,a₁]
  split
  · next e =>
    rw [ite_eq_left e] at t
    exact ⟨rfl,t,by unfold Plan.hunt; omega⟩
  · next e =>
    rw [ite_eq_right e] at t
    exact ⟨a₁,t,by unfold Plan.hunt; omega⟩

end GMP.Queries.Posts
