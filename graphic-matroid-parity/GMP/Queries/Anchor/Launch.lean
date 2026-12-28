import GMP.Queries.Anchor.Setup

/-!
# Installing a newly prepared graph into its empty network
-/

namespace GMP.Queries.Anchor

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)
open Ordered (Table)

abbrev Test (a d : ℕ) (A Y : Type) := Bridge.Test a (Item A) (Tuple (d+1)) Y
abbrev Ready (a d : ℕ) (A : Type) := Bridge.Ready a (Item A) (Tuple (d+1))

variable {A Y : Type} {a d L H K n C : ℕ} {z : A} {q : Table} {t : Test a d A Y}
  {s : Entries A d} {x : Multiset (Entry A d)} {E : Bridge.Config}
  {rate : ℕ → ℕ} {r : Ready a d A}

def defaultRow (z : A) (d : ℕ) : Item A × Tuple (d+1) := ((0,z),zero (d+1))

def launch (z : A) (a d : ℕ) (t : Test a d A Y) (s : Start A d × Ready a d A) :
    Run (Directory × Ready a d A) :=
  Cost.bind (frame (setup z d) ((s.1.1.1,s.2),s.1)) fun v =>
  let r := frame (Bridge.stock a t (defaultRow z d) (Generation.read (blank z d)))
    (v.2.1,(v.1.1,v.2.2),v.1.2)
  ((r.1.1,r.1.2.2),r.2)

theorem launch_checked (b : Scalar Bit A) (w : Works (viewTest t) rate)
    (z : A) : Checked Bit (launch z a d t) := by
  certify_cost [setup_checked b z d,Bridge.stock_checked (.pair .index b)
    (tuple (d+1)) w (defaultRow z d) (Generation.read_expr (edge_scalar b d) (blank z d))]

def openingPrice (a d h u : ℕ) := setupPrice d h+2+Bridge.initialWork a u 1

theorem Permitted.launch (b : Permitted E C L H K q x) (l : rows z d s n = x)
    (w : Works (viewTest t) rate) (pos : 0 < E.F) (start : Bridge.Empty E a t r)
    (u : ℕ) :
    let v := Anchor.launch z a d t (((n,E.h),(L,H,K),q,s),r)
    v.1.1.2 = q ∧ (∃ f, Model E C L H K x v.1.1 f ∧
      Bridge.Live E a t (graph v.1.1 f L H K x) u
        (free (Pool.Valid (E.capacity a))) v.1.2 (x.map strip) 0) ∧
    v.2 ≤ (n+1)*openingPrice a d E.h (rate E.h) := by
  obtain ⟨old,⟨f,m,g⟩,time⟩ := b.setup l
  obtain ⟨_,active,k⟩ := Bridge.stock_spec w pos (defaultRow z d) start
    m.fit g (fun i _ => le_refl 1) u
  rw [transfer] at active
  refine ⟨old,⟨_,m,active⟩,?_⟩
  simp only [Anchor.launch,Cost.bind,frame]
  unfold openingPrice
  rw [Nat.mul_add,Nat.mul_add,Nat.add_mul _ 1 (Bridge.initialWork _ _ _),Nat.one_mul]
  omega

end GMP.Queries.Anchor
