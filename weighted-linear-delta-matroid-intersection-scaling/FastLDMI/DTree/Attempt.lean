import FastLDMI.DTree.View

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # A search using arbitrary injective arrays of labels -/

open Arms.Dag MM Blocking.Emit
namespace Match
variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    {p : Finset T} {q : Finset V} {t : Finset T} {s : Finset V}
    {α : P → T} {β : Q → V} {A : LDMI.Mat (Axes T V) K}

variable {m n : ℕ}

variable [DecidableEq K] {f : Access T V K} {γ : Fin m → T} {δ : Fin n → V}


def attempt (γ : Fin m → T) (δ : Fin n → V) (f : Access T V K) :
    Result (Option (Win T V)) :=
  let u := Index.numbers m
  let v := Index.numbers n
  let x := smallTable u.value v.value γ δ f
  let y := search x.value
  let z := unpack u.value v.value γ δ y.value
  ⟨z.value,u.cost+v.cost+x.cost+y.cost+z.cost+steps [
    .read,.jump,.read,.jump,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,
    .read,.jump,.read,.read,.read,.read,.read,.jump,.write]⟩

private theorem attempt_charge {i j k s h m n : ℕ}
    (a : i ≤ 16*(m+1)^2) (b : j ≤ 16*(n+1)^2)
    (c : k ≤ 800*(m+n+1)^2)
    (d : s ≤ 650000000*(m+n+1)^2)
    (e : h ≤ 45+25*(m+n)) :
    i+j+k+s+h+23 ≤ 700000000*(m+n+1)^2 := by
  nlinarith [Nat.zero_le (m*n)]

theorem attempt_ok (a : Function.Injective γ) (b : Function.Injective δ)
    (s : Serves f A) (t : Alt A) :
    Correct A (pool γ) (pool δ) (attempt γ δ f).value ∧
    (attempt γ δ f).cost ≤ 700000000*(m+n+1)^2 := by
  let u := Index.numbers m
  let v := Index.numbers n
  let x := smallTable u.value v.value γ δ f
  let y := search x.value
  let z := unpack u.value v.value γ δ y.value
  obtain ⟨r,c⟩ := smallTable_ok u.value v.value γ δ s
  have z₀ : x.value = restricted A γ δ := r
  obtain ⟨r₁,c₁⟩ := search_ok x.value (by rw [z₀]; exact restricted_alt t γ δ)
  rw [z₀] at r₁
  have r' : HI.Correct (restricted A γ δ) y.value := by unfold y; rw [z₀];exact r₁
  obtain ⟨r₂,c₂⟩ := unpack_ok u.value v.value a b r'
  rw [Index.length,Index.length,Fintype.card_fin,Fintype.card_fin] at c c₂
  refine ⟨r₂,?_⟩
  change u.cost+v.cost+x.cost+y.cost+z.cost+23 ≤ _
  exact attempt_charge (Index.numbers_cost m) (Index.numbers_cost n) c c₁ c₂

end Match

end
end FastLDMI.DTree
