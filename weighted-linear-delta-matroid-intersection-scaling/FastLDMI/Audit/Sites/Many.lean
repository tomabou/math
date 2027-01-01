import FastLDMI.Audit.Sites.Bake
import FastLDMI.Audit.Sites.Forest
import FastLDMI.Arms.TJ.Multiple

/-!
Both the many-source and single-source programs now take only their
actual zone descriptors, supplied by the caller. Array-based dispatch,
response closures and the costs of later calls are preserved exactly.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable [Fintype V] [DecidableEq K] {D : Finset V} {u : V → V}
    {xs l : List V} {C : V → V → K} {y : Many.Extended.Reply V K}

inductive SolveRows (h : V → V) (B : Matrix V V K) (k : ℕ) (xs : List V)
    (D : Finset V) (u : V → V) (C : V → V → K) :
    List V → Many.Extended.Reply V K → ℕ → Prop
  | nil : SolveRows h B k xs D u C [] BuildMany.empty BuildMany.fee
  | cons {x l P N a b c y} :
      SplitRows h B k xs D P a →
      ForestRows h B k D u P N b →
      BakeRows xs D u x l (panelRows B xs.toFinset D u x l C N xs.length) y c →
      SolveRows h B k xs D u C (x::l) y (BuildMany.fee+a+b+c)

theorem solve_iff (v : Ready d xs) :
    BuildMany.Solve d h B k xs.toFinset D u C l y m ↔ SolveRows h B k xs D u C l y m := by
  constructor
  · intro z
    cases z with
    | nil => exact .nil
    | cons a b c =>
      obtain ⟨P,p,rfl,e⟩ := split_pad v a
      obtain ⟨N,q,rfl,t⟩ := forest_pad e b
      rw [← v.len] at c
      exact .cons p q ((bake_iff v t).mp c)
  intro z
  cases z with
  | nil => exact .nil
  | cons p q c =>
    obtain ⟨a,e⟩ := p.exact v
    obtain ⟨b,t⟩ := forest_drop e q
    rw [v.len] at c
    exact .cons a b ((bake_iff v t).mpr c)

theorem many_iff (v : xs = order d s) :
    Many.Extended.machine d k (h,B,s,D,u,l,C) y m ↔ SolveRows h B k xs D u C l y m := by
  have p : Ready d xs := v.symm ▸ ready d s
  have e : xs.toFinset = s := by rw [v,order_set]
  have q := solve_iff (d:=d) (B:=B) (h:=h) (k:=k) (D:=D) (u:=u) (C:=C) (l:=l)
    (y:=y) (m:=m) p
  rw [e] at q
  exact q

end FastLDMI.Audit.Sites
