import FastLDMI.DTree.Rapid.Chain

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

/-! # Dense realization for a given trial selection -/

def execute (u : Index I) (o : Index (Axes T I)) (p : Online.Layout g T R) (g₀ : Kernels)
    (a z : Heads g) (ψ : R → V) (E : Matrix T T K) (F : Matrix T V K)
    (B : Matrix V V K) (j : I) (w : Finset I) (ask : Children g K) :=
  let s := schedule u j a z w
  let r := seed K u p z
  let A := packed p a z ψ E F B
  let t := chain o p g₀ a z ψ E F B j s.value.action s.value.order A.value r.value ask
  (⟨(t.value,s.value),s.cost+r.cost+A.cost+t.cost+steps
    [.read,.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.read,
    .read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,
    .write,.write]⟩ : Result (State g T K R × Plan I))

theorem execute_ok (h : MM.Realizes g₀ ε S T' C D) (sc : Quote C D ε p.slots.len U H)
    (u : Index I) (o : Index (Axes T I)) (t : Alt E) (q : Alt B)
    (r : IsUnit (table a (atoms K z) E F B).det)
    (ps : ∀ i ≠ j, ∀ x, ψ (p.lookup i x) = x.val)
    (rs : ∀ i ∈ agenda j a z w, Pays post fee ask i (dummy K z i)) :
    let y := execute u o p g₀ a z ψ E F B j w ask
    let d := agenda j a z w
    y.value.2.action = d ∧ y.value.2.lights = d.erase j ∧
      Consequence a z E F B d (d.erase j) post p.slots.len y.value.1 ∧
      y.value.1.table.patches = [] ∧
      (y.cost:ℝ) ≤ stageFee H p.slots.len (Fintype.card V) 0 (Fintype.card T) d.card +
        ∑ i ∈ d, fee i (y.value.1.replies i) := by
  let d := agenda j a z w
  let y := schedule u j a z w
  let v := seed K u p z
  let A := packed p a z ψ E F B
  let z' := chain o p g₀ a z ψ E F B j d y.value.order A.value (dummy K z) ask
  obtain ⟨m,q₀,l,e,j₀⟩ := schedule_ok u j a z w
  obtain ⟨s,j₁⟩ := seed_ok K u p z
  obtain ⟨b,j₂⟩ := packed_ok p a z ψ E F B
  obtain ⟨g,h₀,f⟩ := Rapid.chain_ok h sc o t q b (agenda_quiet K j a z w) (mem_insert_self ..)
    r l e ps rs
  have o₀ : y.value.order.length ≤ d.card := by
    rw [← List.toFinset_card_of_nodup l,e]; exact card_le_card (erase_subset _ _)
  obtain ⟨f₀,f₁⟩ := fits u o p
  have r₀ := gross (t:=Fintype.card T) (M:=0) sc.large f₀ f₁ (child_le p j) o₀
  have b₀ : y.cost+v.cost+A.cost+44 ≤ prepareFee u.len p.slots.len (Fintype.card V) := by
    unfold prepareFee
    unfold y v A
    omega
  have t₀ : ((y.cost+v.cost+A.cost+44:ℕ):ℝ) ≤ prepareFee u.len p.slots.len (Fintype.card V) :=
    Nat.cast_le.mpr b₀
  refine ⟨m,q₀,?_⟩
  dsimp only [execute]
  rw [m,s]
  refine ⟨g,h₀,?_⟩
  change ((y.cost+v.cost+A.cost+z'.cost+44:ℕ):ℝ) ≤ _ + ∑ i ∈ d,fee i (z'.value.replies i)
  change (z'.cost:ℝ) ≤ chainFee H _ _ _ _ _ _ _ y.value.order.length +
    ∑ i ∈ d,fee i (z'.value.replies i) at f
  push_cast at t₀ ⊢
  linarith only [r₀,t₀,f]

end Rapid

end
end FastLDMI.DTree
