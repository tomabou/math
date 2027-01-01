import FastLDMI.Window.Tourney.Minimum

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

def favor (g : V → V → Result ℤ) : Option (V × V) → Option (V × V) → Result Bool
  | _,none => ⟨true,steps [
      .read,.jump,.read,.read,.read,.write]⟩
  | none,some _ => ⟨false,steps [
      .read,.jump,.read,.read,.jump,.read,.read,.write]⟩
  | some p,some q =>
    let a := g p.1 p.2
    let b := g q.1 q.2
    ⟨decide (a.value ≤ b.value),a.cost+b.cost+steps [
      .read,.jump,.read,.read,.jump,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.jump,.jump,.write]⟩

theorem favor_ok (p : Cheap g) (x y : Option (V × V)) :
    (if (favor g x y).value then Favored g x y else Favored g y x) ∧
    (favor g x y).cost ≤ 190 := by
  cases x <;> cases y <;> simp [favor,Favored,steps]
  rename_i a b
  have k := p a.1 a.2
  have t := p b.1 b.2
  unfold key
  split <;> omega

def join (g : V → V → Result ℤ) (x y : Heap V) :=
  let q := favor g (peek x) (peek y)
  let z := if q.value then Heap.fork (peek x) x y else Heap.fork (peek y) y x
  (⟨z,q.cost+steps [
    .read,.jump,.jump,.read,.read,.read,.read,.read,.read,.read,
    .read,.jump,.jump,.read,.read,.read,.read,.read,.read,.read,
    .read,.jump,.jump,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.write,.write,.write,.write]⟩ : Result (Heap V))

theorem join_ok (p : Cheap g) (u : Fit g d A x) (v : Fit g d B y)
    (e : Disjoint A B) :
    Fit g (d+1) (A ∪ B) (join g x y).value ∧ (join g x y).cost ≤ 230 := by
  obtain ⟨r,w⟩ := favor_ok p (peek x) (peek y)
  refine ⟨?_,Nat.add_le_add_right w 40⟩
  dsimp only [join]
  split at r <;> rename_i h <;> simp only [h,if_true,if_false] at *
  · exact .fork u v e r
  rw [union_comm]
  exact .fork v u e.symm r

end Tourney

end
end FastLDMI.Gliding
