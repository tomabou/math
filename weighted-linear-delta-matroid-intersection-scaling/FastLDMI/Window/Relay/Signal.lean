import FastLDMI.Window.Cache.Solve

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Relay
variable {b : V → Bool} {v : Index V} {r₀ : Option V → ℕ}

/-! # Enumerating inserted directions by marking only the former sides -/

def record (d : Desk V K) (r : V → V) (i : V) :=
  0 < d.stamp i ∧ d.coeff i ≠ 0 ∧ d.tag r i ≠ d.source i

instance recDecide (d : Desk V K) (r : V → V) (i : V) : Decidable (record d r i) := by
  unfold record
  infer_instance

def indicate (d : Desk V K) (r : V → V) :
    List V → Result (V → Bool)
  | [] => ⟨fun _ => false,steps [.read,.jump,.write]⟩
  | i::l =>
    let a := indicate d r l
    ⟨if record d r i then Function.update a.value (d.source i) true else a.value,
      a.cost+steps [.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.read,.jump,
        .read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.read,
        .jump,.read,.jump,.read,.jump,.read,.read,.read,.jump,.read,.read,.write,.write]⟩

omit [Fintype V] in
theorem indicated (d : Desk V K) (r : V → V) (l : List V) :
    (∀ j, (indicate d r l).value j = true ↔ ∃ i ∈ l, record d r i ∧ d.source i = j) ∧
      (indicate d r l).cost ≤ 3+37*l.length := by
  induction l with
  | nil => simp [indicate,steps]
  | cons i l ih =>
    simp only [indicate,steps,List.length_cons,List.length_nil]
    refine ⟨?_,by omega⟩
    intro j
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    by_cases h : record d r i
    · by_cases k : d.source i = j
      · subst j; simp [h]
      simp [h,Ne.symm k,k,ih.1 j]
    simp [h,ih.1 j]

def markAll (v : Index V) (d : Desk V K) (r : V → V) :=
  let a := indicate d r v.list
  (⟨a.value,a.cost+v.len+steps [.read,.read,.jump,.read,.write]⟩ : Result (V → Bool))

omit [Fintype V] in
theorem markAll_ok (v : Index V) (t : d.Plays D s R p) :
    (∀ j, (markAll v d D.hub).value j = true ↔ extra s (some j)) ∧
    (markAll v d D.hub).cost ≤ 8+38*v.len := by
  refine ⟨?_,?_⟩
  · intro j
    rw [markAll,(indicated _ _ _).1]
    simp only [v.contains,record,t.owner,t.side,t.stamp,t.coeff,extra]
    grind
  have z : (indicate d D.hub v.list).cost ≤ 3+37*v.len := (indicated d D.hub v.list).2
  simp only [markAll,steps,List.length_nil,List.length_cons]
  omega

end Relay

end
end FastLDMI.Gliding
