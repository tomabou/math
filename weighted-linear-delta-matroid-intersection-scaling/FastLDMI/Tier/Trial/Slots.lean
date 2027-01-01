import FastLDMI.Tier.Trial.All

/-! # Scalar decoding of a physical or auxiliary coordinate -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trial
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier
noncomputable section
open Material
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V}
  {C D : Fin m → Prop} {E T : Finset (Fin n)} {w u a : Fin n} {i : Fin m}
  {R S : Grid (Fin m) (Fin n) K} {G G' : Sq K (m+n)}
  {L B : Sq K m} {v : Batch.Frame V K} {P : Packet (Fin m) K}

variable {L₀ : Finset V} {A : Polar.Change (Fin m) K}
  {E₀ : Finset (Fin (k+k))} {G₀ G₁ : Square K m k}
  {i₀ j₀ : Fin k}

def splitIndex (j : Fin (m+n)) : Pulse (Fin m ⊕ Fin n) :=
  verified (lt j.val m) (P := fun b => b = true ↔ j.val < m)
    (by simp [Pulse.lt]) fun b h =>
      if t : b then do
        let x ← ref (⟨j.val,h.mp t⟩ : Fin m)
        ref (inl x)
      else
        (minus j.val m).verified (P := fun x => x = j.val - m) rfl fun x a =>
          ref (inr ⟨x,by have := mt h.mpr t; omega⟩)

theorem splitIndex_time (j : Fin (m+n)) : (splitIndex j).time ≤ 12 := by
  simp only [splitIndex,verified_time,Pulse.lt]
  split <;> simp only [ref_time,bind_time,Pulse.minus,verified_time] <;> decide

theorem splitIndex_inl (j : Fin m) :
    (splitIndex (Fin.castAdd n j)).val = inl j := by
  simp [splitIndex,verified_val,Pulse.lt,j.isLt]

theorem splitIndex_inr (j : Fin n) :
    (splitIndex (Fin.natAdd m j)).val = inr j := by
  simp [splitIndex,verified_val,Pulse.lt,Pulse.minus]

theorem splitIndex_val (j : Fin (m+n)) :
    (splitIndex j).val = finSumFinEquiv.symm j := by
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  rw [Equiv.symm_apply_apply]
  cases i with
  | inl i => exact splitIndex_inl _
  | inr i => exact splitIndex_inr _

def slot (a : Fin (k+k)) : Fin k :=
  Sum.elim id id (finSumFinEquiv.symm a)

def owner (a : Fin (k+k)) : Pulse (Fin k) := do
  let i ← splitIndex a
  Pulse.view i ref ref

theorem owner_time (a : Fin (k+k)) : (owner a).time ≤ 18 := by
  have h := splitIndex_time a
  simp only [owner,bind_time,Pulse.view]
  cases (splitIndex a).val <;> simp only [Sum.elim_inl,Sum.elim_inr,ref_time] <;> omega

theorem owner_val (a : Fin (k+k)) : (owner a).val = slot a := by
  rw [owner,bind_val,splitIndex_val,slot]
  cases finSumFinEquiv.symm a <;> rfl

@[simp] theorem slot_left (j : Fin k) : slot (left j) = j := by
  simp only [slot,← splitIndex_val,left,splitIndex_inl,Sum.elim_inl,id_eq]

@[simp] theorem slot_right (j : Fin k) : slot (right j) = j := by
  simp only [slot,← splitIndex_val,right,splitIndex_inr,Sum.elim_inr,id_eq]

theorem pieces (a : Fin (k+k)) : a = left (slot a) ∨ a = right (slot a) := by
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective a
  cases i with
  | inl i =>
    left
    exact (congrArg left (slot_left i)).symm
  | inr i =>
    right
    exact (congrArg right (slot_right i)).symm

section
omit [DecidableEq V] [Fintype V] [Field K]

theorem activeAt_slot (F : Jobs V K k) (i : Fin k) (a : Fin (k+k)) :
    a ∈ activeAt F i ↔ slot a = i ∧ (F i).frame.isSome := by
  constructor
  · intro t
    rw [activeAt,activate] at t
    cases h : (F i).frame with
    | none => simp [h] at t
    | some y =>
      simp [h] at t
      rcases t with rfl|rfl <;> simp
  rintro ⟨rfl,b⟩
  rw [activeAt,activate]
  cases h : (F (slot a)).frame with
  | none => simp [h] at b
  | some t =>
    simpa [or_comm] using pieces a

theorem mandatory_slot (F : Jobs V K k) (a : Fin (k+k)) :
    a ∈ mandatory F k ↔ (F (slot a)).frame.isSome := by
  simp [mandatory,set_all,activeAt_slot]

end

omit [Fintype V] [Field K] in
theorem descendant_slot (F : Jobs V K k) (i : Fin k) (a : Fin (k+k)) :
    a ∈ descendants F i ↔
      (slot a).val < i.val ∧ (F (slot a)).item.hub ∈ (F i).item.scope ∧
      (F (slot a)).frame.isSome := by
  rw [descendants,touched_iff]
  constructor
  · rintro ⟨j,t,u,z⟩
    obtain ⟨rfl,b⟩ := (activeAt_slot ..).mp z
    exact ⟨t,u,b⟩
  rintro ⟨t,u,b⟩
  exact ⟨_,t,u,(activeAt_slot ..).mpr ⟨rfl,b⟩⟩

end
end FastLDMI.Tier.Trial
