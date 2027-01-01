import FastLDMI.Window.Class.Sort

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}

/-!
# Direct addresses for equal keys

The representative of a run of equal keys is its last position.
The input order of equal keys is immaterial.
-/

def leader (b : V → Option V) (i : V) := (b i).getD i

def link (q : V → ℤ) (i : V) (l : List V) (b : V → Option V) :=
  match l with
  | [] => i
  | j::_ => if q i = q j then leader b j else i

def label (q : V → ℤ) (init : V → Option V) : List V → Result (V → Option V)
  | [] => ⟨init,steps [.read,.jump,.read,.write]⟩
  | i::l =>
    let r := label q init l
    ⟨Function.update r.value i (some (link q i l r.value)),
      r.cost+steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.jump,.read,.read,
        .read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.write,.write]⟩

def Classes (q : V → ℤ) (l : List V) (b : V → Option V) :=
  (∀ i ∈ l, q (leader b i) = q i) ∧
  ∀ i ∈ l, ∀ j ∈ l, q i = q j → leader b i = leader b j

omit [Fintype V] [DecidableEq V] in
theorem adjacent {b : V → Option V} (u : Classes q l b)
    (t : (i::l).Pairwise (fun x y => q x ≤ q y)) :
    q (link q i l b) = q i ∧ ∀ j ∈ l, q i = q j → link q i l b = leader b j := by
  cases l with
  | nil => simp [link]
  | cons k l =>
    have e := List.pairwise_cons.mp t
    have g : q i ≤ q k := e.1 k List.mem_cons_self
    have a : ∀ j ∈ k::l, q k ≤ q j := by
      intro j y
      rcases List.mem_cons.mp y with rfl|h
      · exact le_rfl
      exact (List.pairwise_cons.mp e.2).1 j h
    by_cases p : q i = q k
    · rw [link,if_pos p,u.1 k List.mem_cons_self]
      exact ⟨p.symm, fun j m q => u.2 _ List.mem_cons_self _ m (p.symm.trans q)⟩
    rw [link,if_neg p]
    exact ⟨rfl,fun j m y => (p (le_antisymm g ((a j m).trans y.ge))).elim⟩

end
end FastLDMI.Gliding
