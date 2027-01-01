import FastLDMI.DTree.Rapid.Quote

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

variable [DecidableEq K] {W : Window (Slots T I R) K} {s : Finset (Slots T I R)}

open Arms.Finish
variable {A : LDMI.Mat (Slots T I R) K} {z : Heads g} {ψ : R → V} {H : ℝ}

/-! # Full light pass for dense nodes -/

def light (p : Online.Layout g T R) (g₀ : Kernels) (d : Finset I)
    (A : LDMI.Mat (Slots T I R) K) (r : Replies g K) (ask : Children g K)
    (l : List I) : Result (State g T K R) :=
  let x := start p g₀ d A r
  let b := Blocking.Emit.Seq.count l
  let Z := x.value.2.table.base
  let y := divide p g₀ ask b.value l (.full Z) r
  let u := commit p g₀ l Z y.value
  ⟨⟨u.value,y.value⟩,x.cost+b.cost+y.cost+u.cost+steps [
    .read,.read,.read,.read,.read,.jump,.read,.read,.jump,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .write,.read,.read,.jump,.read,.read,.read,.read,.read,.read,
    .read,.jump,.read,.read,.read,.read,.read,.write,.write,.write]⟩

theorem light_ok (h : MM.Realizes g₀ ε S T' C D) (sc : Quote C D ε p.slots.len U H)
    (t : Alt E) (q : Alt B) (m : Models c ∅ (signals r)) (a' : A = Slots.read a E F B c)
    (s : Quiet a (signals r) d) (u : IsUnit (table a (signals r) E F B).det)
    (nd : l.Nodup) (o : mass g l ≤ p.slots.len)
    (all : ∀ j ∈ l, Offered c j (p.lookup j) ∧ j ∈ d ∧ Pays post fee ask j (r j)) :
    let z := light p g₀ d A r ask l
    (∀ j ∈ l, post j (z.value.replies j)) ∧
    (∀ j ∉ l, z.value.replies j = r j) ∧
    (∃ b c', Width p.slots.len b ∧ Stage a E F B b d l.toFinset c' z.value) ∧
    z.value.table.patches = [] ∧
    (z.cost:ℝ) ≤ startFee H p.slots.len 0 (Fintype.card T+2*d.card) +
      (∑ j ∈ l.toFinset, fee j (z.value.replies j)) := by
  let x := start p g₀ d A r
  let Z := x.value.2.table.base
  let y := divide p g₀ ask l.length l (.full Z) r
  let f := commit p g₀ l Z y.value
  obtain ⟨w,e,_,k,t₀⟩ := boot h sc.density t q m a' s u
  have v : Slots.Valid a E F B d ∅ c (signals r) Z := by
    rw [show Z = _ from k.symm]
    exact e.active
  have need : Needs p d ∅ c post fee ask r l := by
    intro i n
    obtain ⟨a,b,c⟩ := all i n
    exact ⟨a,b,by simp,c⟩
  obtain ⟨c₁,Z₁,p₁,t₁⟩ := divide_ok h sc.density t q l.length le_rfl nd v
    (W:=.full Z) (fun _ _ _ _ => rfl) need
  obtain ⟨p₂,t₂⟩ := commit_ok h sc.density o v.alt p₁.valid.alt p₁.pivot
  have u₁ := p₁.valid
  rw [union_empty] at u₁
  have l₀ : l.length ≤ mass g l := by have i := length_le_mass g l;omega
  dsimp only [light]
  rw [Blocking.Emit.Seq.count_eq]
  refine ⟨p₁.served,p₁.outside,?_,?_,sc.light o l₀ t₀ t₁ t₂⟩
  · refine ⟨x.value.1,c₁,w,?_⟩
    change Stage _ _ _ _ _ _ _ _ ⟨f.value,y.value⟩
    rw [show f.value = _ from p₂]
    exact ⟨u₁,Arms.Finish.initial u₁.alt _ w.pos⟩
  change f.value.patches = []
  rw [show f.value = _ from p₂]; rfl

end Rapid

end
end FastLDMI.DTree
