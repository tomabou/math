import FastLDMI.Audit.Sites.Signals

/-!
Create the many-source array over arbitrary prior contents. The first
component is the compact list of source addresses produced by this
same loop. Every address named there has already been written to the
second array, with its entire packed row installed.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable {N : List (Bundle V K)} {U : List (TF.Entry V K)} {C : V → V → K}
    {x : V} {xs l : List V} {D : Finset V} {u : V → V}

def rawGather (n : ℕ) (old : V → Fin n → K) (U : List (TF.Entry V K)) (C : V → V → K) :
    (l : List V) → Measured ((Fin l.length → V) × (V → Fin n → K))
  | [] => ⟨(Fin.elim0,old),steps [.read,.jump,.write]⟩
  | i::l =>
    let w := fillRows n U (C i)
    let t := rawGather n old U C l
    ⟨(Fin.cons (α:=fun _ => V) i t.result.1,
        Function.update t.result.2 i w.result),
      steps [.read,.read,.jump,.read,.read,.jump,.read,.read,.write,.write,
        .write,.write] + w.time + t.time⟩

theorem rawGather_exact (n : ℕ) (old : V → Fin n → K) (U : List (TF.Entry V K))
    (C : V → V → K) (l : List V) :
    let z := rawGather n old U C l
    let y := gatherRows n U C l
    z.time = y.time ∧ z.result.1 = y.result.1 ∧ z.result.1 = l.get ∧
    ∀ i ∈ l, y.result.2 i = some (z.result.2 i) := by
  induction l with
  | nil =>
    refine ⟨rfl,rfl,?_,by simp⟩
    funext i; exact Fin.elim0 i
  | cons i l ih =>
    obtain ⟨t,x,g,y⟩ := ih
    simp only [rawGather,gatherRows,t,true_and,← x,g]
    constructor
    · funext j; cases j using Fin.cases <;> rfl
    intro j e
    by_cases h : j = i
    · subst j; simp
    rw [Function.update_of_ne h,Function.update_of_ne h]
    exact y _ ((List.mem_cons.mp e).resolve_left h)

def rawPanel (n : ℕ) (old : V → Fin n → K) (B : Matrix V V K) (s D : Finset V)
    (u : V → V) (x : V) (l : List V) (C : V → V → K) (N : List (Bundle V K)) :
    Measured (PanelData V K (x::l) n) :=
  let t := stage N
  let p := setupRows n B ⟨s,x,0⟩ t.result.1
  let a := openRows s D u N n
  let b := zeros K n
  let z := rawGather n old t.result.1 C (x::l)
  ⟨⟨t.result.1,fun i => z.result.1 (OrderDual.ofDual i),
     ⟨fun j => (z.result.2 j,p.result.1.2),p.result.1.2,p.result.2,a.result⟩⟩,
    t.time+p.time+a.time+z.time+b.time+steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.read,.read,.jump,.write,.write,.write,.write,.write]⟩

theorem rawPanel_exact (n : ℕ) (old : V → Fin n → K) (B : Matrix V V K) (s D : Finset V)
    (u : V → V) (x : V) (l : List V) (C : V → V → K) (N : List (Bundle V K)) :
    let z := rawPanel n old B s D u x l C N
    let y := panelRows B s D u x l C N n
    z.time = y.time ∧ z.result.source = y.result.source ∧
      ∀ i, z.result.tab.sources (z.result.source i) = y.result.tab.sources (z.result.source i) := by
  obtain ⟨t,e,p,v⟩ := rawGather_exact n old (stage N).result.1 C (x::l)
  constructor
  · simp only [rawPanel,panelRows,t]
  constructor
  · simp only [rawPanel,panelRows,e]
  intro i
  simp only [rawPanel,panelRows,p,v _ (List.get_mem _ _)]
  rfl

end FastLDMI.Audit.Sites
