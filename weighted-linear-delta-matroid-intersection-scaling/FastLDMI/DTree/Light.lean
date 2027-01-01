import FastLDMI.DTree.Boot

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Full light-child subroutine -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}
variable {post : Post g K} {fee : Fee g K} {ask : Children g K} [DecidableEq K]

variable {M : ℕ} {U : ℝ} {r : Replies g K} {A : LDMI.Mat (Slots T I R) K}

def light (p : Layout g T R) (g₀ : Kernels) (d : Finset I)
    (A : LDMI.Mat (Slots T I R) K) (r : Replies g K) (ask : Children g K)
    (l : List I) : Result (State g T K R) :=
  let x := start p g₀ d A r
  let y := run p g₀ x.value.1 ask x.value.2 l
  ⟨y.value,x.cost+y.cost+steps [.read,.read,.read,.read,.read,.jump,.read,.read,
    .read,.read,.read,.read,.jump,.write]⟩

theorem light_ok (h : MM.Realizes g₀ ε S T' C D) (sc : Scale C D ε p.slots.len M U)
    (t : Alt E) (q : Alt B) (m : Models c ∅ (signals r)) (a' : A = Slots.read a E F B c)
    (s : Quiet a (signals r) d) (u : IsUnit (table a (signals r) E F B).det)
    (nd : l.Nodup)
    (all : ∀ j ∈ l, Offered c j (p.lookup j) ∧ j ∈ d ∧ Pays post fee ask j (r j)) :
    let z := light p g₀ d A r ask l
    (∀ j ∈ l, post j (z.value.replies j)) ∧
    (∀ j ∉ l, z.value.replies j = r j) ∧
    (∃ b c', Width p.slots.len b ∧ Stage a E F B b d l.toFinset c' z.value) ∧
    (z.cost:ℝ) ≤ 14 + startFee U p.slots.len M (Fintype.card T+2*d.card) +
      debit U p.slots.len (Fintype.card V) M l.length +
      (∑ j ∈ l.toFinset, fee j (z.value.replies j)) := by
  let x := start p g₀ d A r
  let y := run p g₀ x.value.1 ask x.value.2 l
  obtain ⟨w,e,v,a₁⟩ := boot h sc t q m a' s u
  have a₂ : x.value.1 ≤ p.slots.len+1 := by
    have t : (x.value.1-1)^2 ≤ p.slots.len := w.lower
    nlinarith [show x.value.1 - 1 ≤ (x.value.1-1)^2 from by nlinarith,
      show x.value.1 ≤ x.value.1-1+1 from by omega]
  obtain ⟨a₃,f,⟨c',j⟩,f₀,h₀,y₀⟩ := e.run_ok h t q a₂ nd (fun i n => by
    obtain ⟨k,m,p⟩ := all i n
    exact ⟨k,m,by simp,p⟩)
  rw [union_empty] at j
  refine ⟨a₃,f,⟨_,_,w,j⟩,?_⟩
  have o : f₀*x.value.1 ≤ l.toFinset.card := by
    rw [v,List.length_nil,zero_add] at h₀
    rw [List.toFinset_card_of_nodup nd]
    exact (Nat.le_add_right _ _).trans h₀.le
  have ch := pass_charge p sc w l.toFinset o
  rw [List.toFinset_card_of_nodup nd] at ch
  change ((x.cost+y.cost+14:ℕ):ℝ) ≤ 14 + _ + _ +
    (∑ j ∈ l.toFinset, fee j (y.value.replies j))
  push_cast
  linarith only [a₁,y₀,ch]

end Online

end
end FastLDMI.DTree
