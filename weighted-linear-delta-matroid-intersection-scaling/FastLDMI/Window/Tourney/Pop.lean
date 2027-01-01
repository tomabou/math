import FastLDMI.Window.Tourney.Join

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Tourney
open MM (Result)
open Arms.Dag (steps)
variable {V : Type} [DecidableEq V]
  {A B C : Finset (V × V)} {q : V → ℤ} {i j k : V}
  {s t : List V} {r h : V × V} {a b n d : ℕ}
  {u l : ℤ} {z : Option (V × V)} {g : V → V → Result ℤ}
variable {x y : Heap V}

def pop (g : V → V → Result ℤ) : Heap V → Result (Heap V)
  | .empty => ⟨.empty,steps [.read,.jump,.write]⟩
  | .row j s => ⟨.row j s.tail,steps [
      .read,.jump,.read,.read,.jump,.read,.read,.write,.write,.write]⟩
  | .fork _ x y =>
    let a := pop g x
    let b := join g a.value y
    ⟨b.value,a.cost+b.cost+
      steps [
        .read,.jump,.jump,.read,.read,.read,.read,.read,.read,.read,
        .read,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩

theorem erase_cell (p : i ∉ s) : (cells j (i::s)).erase (i,j) = cells j s := by
  ext r
  rcases r with ⟨a,b⟩
  simp only [mem_erase,member,List.mem_cons,Prod.mk.injEq]
  by_cases q : a = i
  · subst a
    simp [p]
  simp [q]

theorem pop_ok (p : Cheap g) (u : Fit g d A x) (e : peek x = some r) :
    Fit g d (A.erase r) (pop g x).value ∧ (pop g x).cost ≤ 10+250*d := by
  induction u with
  | empty => contradiction
  | @row d j s a w =>
    cases s with
    | nil => contradiction
    | cons i t =>
      cases e
      obtain ⟨k,p₀⟩ := List.nodup_cons.mp a
      rw [erase_cell k]
      exact ⟨.row p₀ (List.pairwise_cons.mp w).2,Nat.le_add_right _ _⟩
  | @fork d U W h k x y v₀ z₀ ih _ =>
    obtain ⟨a₀,b₀⟩ := ih e
    have u₁ := x.minimum.1 _ e
    have k₁ := Finset.disjoint_left.mp v₀ u₁
    have v₁ : Disjoint (U.erase r) W := v₀.mono_left (erase_subset _ _)
    obtain ⟨c,f⟩ := join_ok p a₀ y v₁
    rw [pop,erase_union_distrib,erase_eq_of_notMem k₁]
    refine ⟨c,?_⟩
    dsimp only [steps,List.length_cons,List.length_nil]
    omega

end Tourney

end
end FastLDMI.Gliding
