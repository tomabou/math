import FastLDMI.Audit.Sites.KeyForest
import FastLDMI.Audit.Sites.KeyPanel
import FastLDMI.Audit.Sites.Many

/-!
For any initial row list and mask loaded by the caller, the generated
child masks are paid by the solver itself. This includes calls through
both the splitter and the many-source stack. The output response
procedures agree, including the charge for every future call.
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
    {bit : V → Bool} {M : Mask V}

inductive SolveKeys (z : Audit.Sparse.Buffer V) (h : V → V) (B : Matrix V V K) (k : ℕ)
    (xs : List V) (M : Mask V) (D : Finset V) (bit : V → Bool) (u : V → V)
    (C : V → V → K) : List V → Many.Extended.Reply V K → ℕ → Prop
  | nil : SolveKeys z h B k xs M D bit u C [] BuildMany.empty BuildMany.fee
  | cons {x l P N a b c y} :
      SplitKeys z h B k xs D P a →
      ForestKeys z h B k D bit u P N b →
      BakeKeys xs M bit u x l (panelKeys B M bit u x l C N xs.length) y c →
      SolveKeys z h B k xs M D bit u C (x::l) y (BuildMany.fee+a+b+c)

theorem solve_keys (z : Audit.Sparse.Buffer V) (a : M.Shows xs.toFinset)
    (b : ∀ i, bit i = true ↔ i ∈ D) :
    SolveRows h B k xs D u C l y m ↔ SolveKeys z h B k xs M D bit u C l y m := by
  constructor
  · intro q
    cases q with
    | nil => exact .nil
    | cons t i g =>
      obtain ⟨P,r,rfl⟩ := split_keys z t
      obtain ⟨W,w,rfl,v⟩ := forest_keys z b r.exact.2 i
      rw [← panelKeys_exact v a b] at g
      exact .cons r w ((bakeKeys_iff a b _).mpr g)
  intro q
  cases q with
  | nil => exact .nil
  | cons t i g =>
    obtain ⟨p,v⟩ := t.exact
    obtain ⟨r,y⟩ := forest_forget b v i
    rw [panelKeys_exact y a b] at g
    exact .cons p r ((bakeKeys_iff a b _).mp g)

theorem many_keys (z : Audit.Sparse.Buffer V) (v : xs = order d s)
    (a : M.Shows s) (b : ∀ i, bit i = true ↔ i ∈ D) :
    Many.Extended.machine d k (h,B,s,D,u,l,C) y m ↔
      SolveKeys z h B k xs M D bit u C l y m :=
  (many_iff v).trans (solve_keys z (by rw [v,order_set]; exact a) b)

end FastLDMI.Audit.Sites
