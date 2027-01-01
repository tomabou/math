import FastLDMI.Window.Warm.Snip

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}

/-!
# Selecting a representative in one old rank

The query uses only the old hub, the drift entry, and the stored two-term
description of the new column. It does not inspect a dense column.
-/

def projector (z : Trace V) (m : V → V) (f : V → K) (i j : V) : Result K :=
  ⟨if z.on i then (if i = j then 1 else 0) + (if i = m j then f j else 0) else 0,
    steps [.read,.read,.read,.read,.jump,.read,.read,.jump,.read,.write,.read,.read,.read,
      .read,.jump,.read,.read,.read,.read,.add,.write]⟩

def peek [DecidableEq K] (d : Desk V K) (z : Trace V) (m : V → V) (f : V → K) (i j : V) :=
  let a := projector z m f i j
  let b := projector z m f i (d.source j)
  (⟨decide (a.value - d.coeff j * b.value ≠ 0),a.cost+b.cost+steps [
    .read,.read,.read,.read,.read,.jump,.read,.write,.read,.read,.read,.jump,.read,.read,
    .read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.mul,.read,.add,.read,
    .jump,.write]⟩ : Result Bool)

def pickFirst (u : V → Result Bool) : List V → Result (Option V)
  | [] => ⟨none,steps [.read,.jump,.write]⟩
  | i::l =>
    let x := pickFirst u l
    let r := u i
    ⟨if x.value.isSome then x.value else if r.value then some i else none,
      x.cost+r.cost+steps [.read,.jump,.read,.read,.read,.jump,.read,.write,.read,.read,
        .jump,.read,.write,.read,.jump,.read,.jump,.read,.write,.write]⟩

def Marked (g : V → ℕ) (F : V → Prop) (l : List V) : Option V → Prop
  | none => ∀ j ∈ l, ¬F j
  | some i => i ∈ l ∧ F i ∧ ∀ j ∈ l, F j → g i ≤ g j

omit [Fintype V] [DecidableEq V] in
theorem mark_ok {u : V → Result Bool} {F : V → Prop}
    (x : ∀ i, (u i).value = true ↔ F i) (v : ∀ i, (u i).cost ≤ κ)
    (w : l.Pairwise fun i j => g j < g i) :
    Marked g F l (pickFirst u l).value ∧ (pickFirst u l).cost ≤ 3+(20+κ)*l.length := by
  induction l with
  | nil => simp [pickFirst,Marked,steps]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp w
    obtain ⟨t,h⟩ := ih b
    have e := v i
    simp only [pickFirst,steps,List.length_nil,List.length_cons]
    refine ⟨?_,by rw [Nat.mul_succ]; omega⟩
    cases y : (pickFirst u l).value with
    | none =>
      rw [y] at t
      simp only [Option.isSome_none,Bool.false_eq_true,if_false]
      split
      · refine ⟨List.mem_cons_self,(x _).mp (by assumption),?_⟩
        intro j m z
        rw [(List.mem_cons.mp m).resolve_right (fun r => t _ r z)]
      intro j m z
      rcases List.mem_cons.mp m with rfl|k
      · exact (by assumption : ¬(u j).value = true) ((x _).mpr z)
      exact t _ k z
    | some j =>
      rw [y] at t
      simp only [Option.isSome_some,if_true]
      refine ⟨List.mem_cons_of_mem _ t.1,t.2.1,?_⟩
      intro k r d
      rcases List.mem_cons.mp r with rfl|z
      · exact (a _ t.1).le
      exact t.2.2 k z d

end
end FastLDMI.Gliding
