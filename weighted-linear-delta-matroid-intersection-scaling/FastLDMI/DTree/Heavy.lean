import FastLDMI.DTree.Sample

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Installing the heavy child via one explicit row and column -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}

variable {z : Heads g} {ψ : R → V} {k : I}


def reload (p : Layout g T R) (a z : Heads g) (ψ : R → V) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) (j : I) (v : Part g j → K)
    (A : LDMI.Mat (Slots T I R) K) : Result (LDMI.Mat (Slots T I R) K) :=
  let i := old T R j
  let x := p.slots.fill 0 (fun k =>
    let y := blend a E F B j (p.rows j) v (mark z ψ k)
    ⟨y.value,y.cost + steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.write,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.write]⟩)
  let q := Batch.change p.slots i x.value A
  let l := Batch.line p.slots i x.value
  ⟨Function.update q.value i l.value,x.cost+q.cost+l.cost+steps
    [.read,.write,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.jump,.read,
      .read,.read,.read,.jump,.read,.read,.read,.write]⟩

omit [Fintype T] [Fintype R] in
theorem reload_ok (p : Layout g T R) (a z : Heads g) (ψ : R → V) (t : Alt E)
    (q : Alt B) (F : Matrix T V K) (j : I) (v : Part g j → K)
    {A : LDMI.Mat (Slots T I R) K} (s : A = Slots.read a E F B (deck T K z ψ)) :
    (reload p a z ψ E F B j v A).value = Slots.read a E F B (swap (deck T K z ψ) j v) ∧
    (reload p a z ψ E F B j v A).cost ≤ 45+(64+118*(p.rows j).len)*p.slots.len := by
  let i := old T R j
  let u := fun k => Channel.pair a E F B (deck T K z ψ k) (.arm j v)
  let y := fun k =>
    let r := blend a E F B j (p.rows j) v (mark z ψ k)
    (⟨r.value,r.cost+22⟩ : Result K)
  let c := swap (deck T K z ψ) j v
  have h := Index.fill_spec (n:=29+118*(p.rows j).len) p.slots 0 y u
    (fun k => (blend_ok a E F B j (p.rows j) v (mark z ψ k)).1) (fun k => by
      have := (blend_ok a E F B j (p.rows j) v (mark z ψ k)).2
      simp only [y]; omega)
  have l : (Batch.line p.slots i u).value = (fun k => if k = i then 0 else -u k) ∧
      (Batch.line p.slots i u).cost ≤ 8+15*p.slots.len :=
    Index.fill_spec (n:=8) p.slots 0 _ _ (fun _ => rfl) (fun _ => le_rfl)
  have r : (Batch.change p.slots i u A).value = (fun k => Function.update (A k) i (u k)) ∧
      (Batch.change p.slots i u A).cost ≤ 8+13*p.slots.len :=
    Index.fill_spec (n:=6) p.slots _ _ _ (fun _ => rfl) (fun _ => le_rfl)
  change Function.update (Batch.change p.slots i (p.slots.fill 0 y).value A).value i
    (Batch.line p.slots i (p.slots.fill 0 y).value).value = Slots.read a E F B c ∧
    (p.slots.fill 0 y).cost+(Batch.change p.slots i (p.slots.fill 0 y).value A).cost+
    (Batch.line p.slots i (p.slots.fill 0 y).value).cost+21 ≤ _
  rw [h.1,l.1,r.1]
  constructor
  · have a' := read_alt a t q F c
    have a₁ : c i = Channel.arm j v := Function.update_self _ _ _
    have a₂ : ∀ k ≠ i, c k = deck T K z ψ k := fun _ h => Function.update_of_ne h _ _
    funext k m
    by_cases e : k = i
    · subst k
      rw [Function.update_self]
      by_cases f : m = i
      · subst m; rw [if_pos rfl,a'.diag]
      rw [if_neg f,a'.skew,Slots.read,a₁,a₂ _ f]
    rw [Function.update_of_ne e]
    by_cases f : m = i
    · subst m
      rw [Function.update_self,Slots.read,a₁,a₂ _ e]
    rw [Function.update_of_ne f,Slots.read,a₂ _ e,a₂ _ f,s]; rfl
  nlinarith only [h.2,l.2,r.2]

end Online

end
end FastLDMI.DTree
