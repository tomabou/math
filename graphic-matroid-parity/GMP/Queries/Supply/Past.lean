import GMP.Queries.Supply.History

/-!
# Paid assembly of the directory of previous thresholds
-/

namespace GMP.Queries.Supply

open GMP.Cost GMP.Structures.Generation GMP.Structures.Mutations
open Anchor (Guide Threshold low)
open Keys (Bit)

variable {A : Type} {d h u : ℕ} {g : Guide A d} {v : Stack.Table}

def ith (v : Stack.Table) (i : ℕ) := (read ((0,0) : Threshold) (v.2,i)).1

def get : Read (ℕ × Array Threshold) Ordered.Pair :=
  fun p =>
  Cost.bind (read ((0,0) : Threshold) (p.1.2,p.2)) fun r =>
  Cost.bind (Cost.mul r.1 p.1.1) fun k =>
  Cost.bind (Cost.add k r.2) fun j =>
  ret (j,r.1)

def sort (z : (ℕ × ℕ) × Stack.Table) : Run Ordered.Table :=
  let r := Ordered.compile get ((z.2.1,z.1.1),z.1.2,z.2.2)
  (r.1.2,r.2)

theorem get_expr : Expr Bit get := by
  certify_cost [read_expr (F := Bit) (.pair .index .index) (0,0)]

theorem sort_checked : Checked Bit sort := by
  certify_cost [Ordered.compile_checked get_expr]

theorem counts (v : Stack.Table) (c : ℕ) :
    Stack.load (Stack.records v v.1) c = (freq (fun i => (ith v i).1) v.1).count c := by
  simp only [Stack.load,Stack.records,collect,Multiset.map_coe,List.map_map]
  rfl

structure Past (g : Guide A d) (h : ℕ) (v : Stack.Table) : Prop where
  size : v.1+1 ≤ 2^h
  token : g.C*g.L ≤ 2^h
  range : ∀ i < v.1, (ith v i).2 < g.L
  limits : Stack.Fits g.C (fun _ => g.K) (Stack.records v v.1)
  previous : ∀ c q, g.cuts c q → (c,q) ∈ Stack.records v v.1

def Ready (g : Guide A d) (h : ℕ) (q : Ordered.Table) :=
  Anchor.History q g.L g.C g.K ∧ Ordered.bits q = h ∧
    ∀ c i, g.cuts c i → low g.L c+i ∈ Ordered.alphabet q

theorem Past.sort (p : Past g h v) :
    let t := Supply.sort ((h,g.L),v)
    Ready g h t.1 ∧ t.2 ≤ (v.1+1)*Ordered.cost h 6 := by
  have small (i) (hi : i < v.1) : (packed g.L (ith v i)).1 < 2^h := by
    have a : (ith v i).1 < g.C := p.limits.1 _ (collect_mem.mpr ⟨i,hi,rfl⟩)
    exact (Anchor.ceiling (c := (ith v i).1) (p.range i hi)).trans_le
      ((Nat.mul_le_mul_right _ a).trans p.token)
  obtain ⟨_,s,t⟩ := Ordered.compile_spec (getKey := get) (z := (g.L,v.2))
    (g := fun i => packed g.L (ith v i)) (fun i _ => ⟨rfl,le_refl 6⟩) p.size small
  refine ⟨⟨limited s p.range ?_,s.scalar,?_⟩,t⟩
  · intro c hc
    rw [← counts]
    exact p.limits.2 _ hc
  · intro c q k
    obtain ⟨i,hi,e⟩ := collect_mem.mp (p.previous c q k)
    change ith v i = (c,q) at e
    obtain ⟨j,hj,r⟩ := s.recordAt hi
    rw [e] at r
    exact Ordered.mem_alphabet.mpr ⟨j,s.size.symm ▸ hj,congrArg Prod.fst r⟩

end GMP.Queries.Supply
