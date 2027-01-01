import FastLDMI.Window.Tourney.Pop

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

variable {s₀ t₀ : List V}

def fromHere (q : V → ℤ) (s : List V) (j : V) :=
  s.filter fun i => decide (0 ≤ q i + q j)

def rows (q : V → ℤ) (s t : List V) := t.map fun j => (j,fromHere q s j)

def suffix (q : V → ℤ) (j : V) : List V → Result (List V)
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | i::s =>
    if 0 ≤ q i + q j then ⟨i::s,steps [
      .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.add,.jump,.read,.read,.write]⟩
    else
      let z := suffix q j s
      ⟨z.value,z.cost+steps [
      .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.add,.jump,.read,.read,.write]⟩

def sweep (q : V → ℤ) : List V → List V → Result (List (V × List V))
  | _,[] => ⟨[],steps [.read,.jump,.write]⟩
  | s,j::t =>
    let h := suffix q j s
    let z := sweep q h.value t
    ⟨(j,h.value)::z.value,h.cost+z.cost+
      steps [
      .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.write,.write,.write,.write]⟩

def Asc (q : V → ℤ) (s : List V) := s.Pairwise (fun i j => q i ≤ q j)

theorem suffix_ok (p : Asc q s) (j : V) :
    (suffix q j s).value = fromHere q s j ∧
    (suffix q j s).cost + 20*(fromHere q s j).length ≤ 20*(s.length+1) := by
  induction s with
  | nil => simp [suffix,fromHere,steps]
  | cons i s ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp p
    rw [suffix]
    split
    · rename_i h
      have k : fromHere q (i::s) j = i::s := by
        apply List.filter_eq_self.mpr
        intro u q₀
        apply decide_eq_true
        rcases List.mem_cons.mp q₀ with rfl|n
        · exact h
        have := a u n
        omega
      rw [k]
      exact ⟨rfl,le_of_eq (show 20+20*(i::s).length = _ by ring)⟩
    rename_i h
    obtain ⟨u,w⟩ := ih b
    have k : fromHere q (i::s) j = fromHere q s j := by simp [fromHere,h]
    simp only [k,steps,List.length_cons,List.length_nil]
    exact ⟨u,by omega⟩

end Tourney

end
end FastLDMI.Gliding
