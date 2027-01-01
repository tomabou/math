import FastLDMI.Window.Spool.Arrays

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Spool
open MM Queue Session Arms.Dag
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m g : V → V} {q : V → ℤ}
  {l : ℤ} {f : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N' L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e N : ℕ}
  {d : MM.Bank} {ε α : ℝ} {c u : Bool} {R T : V → Prop}
  {a p : Slot V K} {s s' : Live V K}
open Foil

def readAt {U : Type} (v : Axis V) (C : Finset V) (x y : V → U) :=
  fill v fun i => ⟨if i ∈ C then x i else y i,
    steps [.read,.read,.read,.jump,.read,.read,.read,.read,.read,.write]⟩

theorem readAt_cost {U : Type} (v : Axis V) (C : Finset V) (x y : V → U) :
    (readAt v C x y).cost ≤ 7+v.len*15 := by
  exact (fill_ok v (fun i => ⟨if i ∈ C then x i else y i,
    steps [.read,.read,.read,.jump,.read,.read,.read,.read,.read,.write]⟩)
    (fun i => if i ∈ C then x i else y i) (n:=10) (fun _ => rfl) (fun _ => le_rfl)).2

def cut (v : Axis V) (p : Plate V K) (C : Finset V) (o : Store V K) :=
  let m := readAt v C o.m p.m
  let q := readAt v C o.q p.q
  let z := readAt v C o.nodes p.nodes
  (⟨⟨m.value,q.value,z.value⟩,m.cost+q.cost+z.cost+steps [.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.write,.write,.write,.write]⟩ : Result (Plate V K))

theorem cut_ok (v : Axis V) (p : Plate V K) (C : Finset V) (o : Store V K) :
    (cut v p C o).value = splitAt p C o ∧ (cut v p C o).cost ≤ 50*(v.len+1) := by
  refine ⟨rfl,?_⟩
  have := readAt_cost v C o.m p.m
  have := readAt_cost v C o.q p.q
  have := readAt_cost v C o.nodes p.nodes
  simp only [cut,steps,List.length_cons,List.length_nil];omega

def stitch (v : Axis V) (p : Plate V K) (C : Finset V) (k : V)
    (l : ℤ) (g : V → K) (X : Matrix V V K) :=
  let y := joinAt p C k l g X
  let m := fill v fun i => ⟨y.m i,steps [.read,.read,.read,.jump,.read,.read,.read,.read,.write]⟩
  let q := fill v fun i => ⟨y.q i,steps [.read,.read,.read,.jump,.read,.read,.read,.read,.read,
    .read,.read,.read,.jump,.read,.add,.write]⟩
  let z := fill v fun i => ⟨y.nodes i,steps [.read,.read,.jump,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.write,.write,.write,.write,.write,.write,.write,.write]⟩
  (⟨⟨m.value,q.value,z.value⟩,m.cost+q.cost+z.cost+steps [.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,.write,.write]⟩ : Result (Plate V K))

theorem array {U : Type} (v : Axis V) (f : V → U) (n : ℕ) :
    (fill v fun i => ⟨f i,n⟩).cost ≤ 7+v.len*(n+5) :=
  (fill_ok v _ f (n:=n) (fun _ => rfl) (fun _ => le_rfl)).2

theorem stitch_ok (v : Axis V) (p : Plate V K) (C : Finset V) (k : V) (l : ℤ) (g : V → K)
    (X : Matrix V V K) :
    (stitch v p C k l g X).value = joinAt p C k l g X ∧
      (stitch v p C k l g X).cost ≤ 70*(v.len+1) := by
  refine ⟨rfl,?_⟩
  have := array v (joinAt p C k l g X).m 9
  have := array v (joinAt p C k l g X).q 16
  have := array v (joinAt p C k l g X).nodes 21
  norm_num [stitch,steps]
  omega

end Spool

end
end FastLDMI.Gliding
