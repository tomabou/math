import FastLDMI.Execution.Carry
import FastLDMI.Pulse.Index

/-! # Test index zero with the returned length of the copy loop -/

open LDMI
namespace FastLDMI.Candidates
open MM (Result)
noncomputable section

variable {A K : Type} {n k : ℕ}
set_option synthInstance.maxSize 2100
set_option maxRecDepth 3200
set_option maxHeartbeats 260000

open Pulse Pulse.Consecutive
variable {B : Type}

/-- This is a dependent continuation of a concrete array copy. The
length used by the guard is the next free address returned by `store`.
The equality is only used to restore the index type. -/
def useFirst (a : Fin n → A) (m : ℕ) (hm : m = n) (none : Unit → Pulse B)
    (go : (Fin n → A) → Fin n → Pulse B) := do
  let i ← restrict m 0
  Pulse.cases i none (fun j => go a (Fin.cast hm j))

def first (l : List A) (old : ℕ → Option A) (none : Unit → Pulse B)
    (go : (Fin l.length → A) → Fin l.length → Pulse B) : Result B :=
  let u := store l old
  have h : u.value.2 = l.length := by rw [show u = _ from store_eq l old]
  let r := useFirst u.value.1 u.value.2 h none go
  ⟨r.val,u.cost + 1 + r.time⟩

def project (p : Pulse B) : Result B := ⟨p.val,p.time⟩

theorem first_eq (l : List A) (old : ℕ → Option A) (none : Unit → Pulse B)
    (go : (Fin l.length → A) → Fin l.length → Pulse B) :
    first l old none go =
      project (do
        let a ← vector l
        let i ← restrict l.length 0
        Pulse.cases i none (go a)) := by
  have aux (u : Result ((Fin l.length → A) × ℕ))
      (e : u = ⟨((vector l).val,l.length),(vector l).time⟩) (h : u.value.2 = l.length) :
      let r := useFirst u.value.1 u.value.2 h none go
      (⟨r.val,u.cost + 1 + r.time⟩ : Result B) =
        project (do
          let a ← vector l
          let i ← restrict l.length 0
          Pulse.cases i none (go a)) := by
    subst u
    rfl
  exact aux _ (store_eq l old) _

end
end FastLDMI.Candidates
