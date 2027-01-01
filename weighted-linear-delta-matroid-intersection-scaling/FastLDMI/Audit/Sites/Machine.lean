import FastLDMI.Audit.Sites.Blank
import FastLDMI.Audit.Sites.KeyMany

/-!
End-to-end many-source refinement from the charged row list and
membership arrays. Sparse guards, address lists, scratch source rows
and the idle query vector all enter with arbitrary prior contents.
Only the clean and sparse input conditions and the depth bound are
used here. The number of pre-existing sources can be zero.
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
    {bit : V → Bool} {M : Mask V} {P : List (Label V K)} {N : List (Bundle V K)}

theorem read_children (c : Fintype.card V ≤ 2^k) (v : Ready d xs)
    (a : Clean h B xs.toFinset) (r : TJ.Sparse h B xs.toFinset D u)
    (p : SplitRows h B k xs D P j) (q : ForestRows h B k D u P N m) :
    ReadsEach xs.toFinset (Loom.flat (blocks N)) := by
  obtain ⟨g,t⟩ := p.exact v
  obtain ⟨L,n,f,d₀,m₀,_⟩ := Seed.split d a r ((card_le_univ _).trans c)
  obtain ⟨rfl,rfl⟩ := g.same f
  exact q.locality c (d:=d) (fun X e =>
    let b : X.site ∈ Sites.project P := List.mem_map_of_mem e
    ⟨t _ e,(m₀ _ b).input,(d₀.march.member b).2.1⟩)

inductive SolveLocal (z : Audit.Sparse.Buffer V) (h : V → V) (B : Matrix V V K) (k : ℕ)
    (xs : List V) (M : Mask V) (D : Finset V) (bit : V → Bool) (u : V → V)
    (C : V → V → K) (old : V → Fin xs.length → K) (idle : V → K) :
    List V → Many.Extended.Reply V K → ℕ → Prop
  | nil : SolveLocal z h B k xs M D bit u C old idle [] BuildMany.empty BuildMany.fee
  | cons {x l P N a b c y} :
      SplitKeys z h B k xs D P a →
      ForestKeys z h B k D bit u P N b →
      BakeKeys xs M bit u x l (localPanel xs old idle B M bit u x l C N) y c →
      SolveLocal z h B k xs M D bit u C old idle (x::l) y (BuildMany.fee+a+b+c)

theorem solve_local_iff (z : Audit.Sparse.Buffer V) (old : V → Fin xs.length → K) (idle : V → K)
    (c : Fintype.card V ≤ 2^k) (v : Ready d xs)
    (a : Clean h B xs.toFinset) (r : TJ.Sparse h B xs.toFinset D u)
    (e : M.Shows xs.toFinset) (b : ∀ i, bit i = true ↔ i ∈ D) :
    SolveRows h B k xs D u C l y m ↔ SolveLocal z h B k xs M D bit u C old idle l y m := by
  constructor
  · intro q
    cases q with
    | nil => exact .nil
    | cons p g w =>
      have t := read_children c v a r p g
      obtain ⟨P,i,rfl⟩ := split_keys z p
      obtain ⟨N,j,rfl,u⟩ := forest_keys z b i.exact.2 g
      refine .cons i j ?_
      rw [localPanel_exact u e b t,bakeKeys_iff e b,rawBake_iff]
      exact w
  intro q
  cases q with
  | nil => exact .nil
  | cons p g w =>
    obtain ⟨i,t⟩ := p.exact
    obtain ⟨j,u⟩ := forest_forget b t g
    rw [localPanel_exact u e b (read_children c v a r i j),bakeKeys_iff e b,rawBake_iff] at w
    exact .cons i j w

theorem machine_local_iff (z : Audit.Sparse.Buffer V) (old : V → Fin xs.length → K)
    (idle : V → K) (c : Fintype.card V ≤ 2^k) (v : Ready d xs)
    (a : Clean h B xs.toFinset) (r : TJ.Sparse h B xs.toFinset D u)
    (e : M.Shows xs.toFinset) (b : ∀ i, bit i = true ↔ i ∈ D) :
    Many.Extended.machine d k (h,B,xs.toFinset,D,u,l,C) y m ↔
      SolveLocal z h B k xs M D bit u C old idle l y m :=
  (many_iff v).trans (solve_local_iff z old idle c v a r e b)

end FastLDMI.Audit.Sites
