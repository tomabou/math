import FastLDMI.DTree.Leaf

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

open MM Arms.Dag

/-! # Linear scans selecting one matching entry of a runtime list -/

namespace Index
variable {p : V → Prop} {n : ℕ} {test : V → Result Bool} {l : List V}
omit [Fintype V] [DecidableEq V]

def walk (fallback : V) (test : V → Result Bool) : List V → Result V
  | [] => ⟨fallback,steps [.read,.jump,.read,.write]⟩
  | i::l =>
    let a := test i
    let b := walk fallback test l
    ⟨if a.value then i else b.value,
      a.cost+b.cost+steps [.read,.jump,.read,.read,.jump,.read,.read,.read,.jump,
        .read,.jump,.read,.read,.write]⟩

theorem walk_cost (u : V) (l : List V) (h : ∀ i, (test i).cost ≤ n) :
    (walk u test l).cost ≤ 4+(14+n)*l.length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [walk,List.length_cons,mul_add,mul_one]
    change (test i).cost + (walk u test l).cost + 14 ≤ _
    have := h i; omega

theorem walk_hit (u : V) (b : ∀ i, (test i).value ↔ p i)
    (v : ∃ i ∈ l, p i) : p (walk u test l).value := by
  induction l with
  | nil => simp at v
  | cons i l ih =>
    rw [walk]
    by_cases q : p i
    · rw [if_pos ((b i).mpr q)]; exact q
    rw [if_neg (mt (b i).mp q)]
    obtain ⟨j,w,t⟩ := v
    exact ih ⟨j,(List.mem_cons.mp w).resolve_left (fun e => q (e ▸ t)),t⟩

def find (x : Index V) (u : V) (test : V → Result Bool) : Result V :=
  let a := walk u test x.list
  ⟨a.value,a.cost+steps [.read,.read,.read,.jump,.write]⟩

theorem find_cost (x : Index V) (u : V) (h : ∀ i, (test i).cost ≤ n) :
    (x.find u test).cost ≤ 9+(14+n)*x.len :=
  by have := walk_cost u x.list h; simp only [find,steps,len,List.length_cons,List.length_nil]; omega

theorem find_hit (x : Index V) (u : V) (b : ∀ i, (test i).value ↔ p i)
    (v : ∃ i, p i) : p (x.find u test).value := by
  obtain ⟨i,n⟩ := v
  exact walk_hit u b ⟨i,x.contains i,n⟩

end Index

variable {r : W → K}

def locate (v : Index W) (ρ : W → V) (h : W) (j : V) : Result W :=
  v.find h fun i => ⟨decide (ρ i = j),steps [.read,.read,.read,.read,.jump,.write]⟩

omit [Fintype V] [Fintype W] [DecidableEq W] in
theorem locate_work (v : Index W) (ρ : W → V) (h : W) (j : V) :
    (locate v ρ h j).cost ≤ 9+20*v.len :=
  v.find_cost (n:=6) _ (fun _ => le_rfl)

omit [Fintype V] [Fintype W] [DecidableEq W] in
theorem locate_eq (v : Index W) (h : W) (j : V) (p : ∃ i, ρ i = j) :
    ρ (locate v ρ h j).value = j :=
  v.find_hit (p:=fun i => ρ i = j) _ (fun _ => decide_eq_true_iff) p

variable [DecidableEq K]

def chooseLeaf (v : Index W) (h : W) (r : W → K) :=
  let i := v.find h fun j => ⟨decide (r j ≠ 0),steps [.read,.read,.read,.jump,.write]⟩
  (⟨if r h = 0 then i.value else h,i.cost+steps
    [.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.write]⟩ : Result W)

omit [Fintype W] [DecidableEq W] in
theorem chooseLeaf_hit (v : Index W) (h : W) (n : r ≠ 0) :
    let i := chooseLeaf v h r
    r i.value ≠ 0 ∧ (r h ≠ 0 → i.value = h) ∧ i.cost ≤ 20+19*v.len := by
  have p : ∃ i, r i ≠ 0 := by by_contra! q; exact n (funext q)
  let test := fun j => (⟨decide (r j ≠ 0),5⟩ : Result Bool)
  let i := v.find h test
  have a : r i.value ≠ 0 := v.find_hit (test:=test) h (fun _ => decide_eq_true_iff) p
  have b : i.cost ≤ 9+19*v.len := v.find_cost (n:=5) h (fun _ => le_rfl)
  change r (if r h = 0 then i.value else h) ≠ 0 ∧
    (r h ≠ 0 → (if r h = 0 then i.value else h) = h) ∧ i.cost+11 ≤ _
  split <;> grind

end
end FastLDMI.DTree
