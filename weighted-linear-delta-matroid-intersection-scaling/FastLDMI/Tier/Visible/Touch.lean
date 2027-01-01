import FastLDMI.Tier.Visible.Vacant

/-! # Neighbor list from pivot mask and probe ownership -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Visible
open Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


def touches (F : Jobs V K k) (h : V) (i : Fin k) := do
  let s ← Pulse.read F i
  let x ← ref s.item
  let y ← ref x.scope
  bit y h

def watches (F : Jobs V K k) (h : V) (i : Fin (GridSize m k)) := do
  let x ← Trial.splitIndex i
  Pulse.view x (fun _ => ref false) fun a => do
    let b ← Trial.splitIndex a
    Pulse.view b (fun _ => ref false) (touches F h)

def neighbor (F : Jobs V K k) (D : Finset (Fin m)) (s : Traverse.Entry V K)
    (i : Fin (GridSize m k)) := do
  let b ← Trial.combine (bit D) (Trial.globalBit F) i
  test b (fun _ => ref true) fun _ => do
    let h ← ref s.origin
    watches F h i

variable {l : Fin (GridSize m k)} {z : V}

omit [Fintype V] [Field K]

theorem watches_val (F : Jobs V K k) (z : V) (i : Fin (GridSize m k)) :
    (watches F z i).val ↔ ∃ α : Fin k, z ∈ (F α).item.scope ∧ i = probe m α := by
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  rw [watches,bind_val,Trial.splitIndex_val,Equiv.symm_apply_apply]
  have r (a : Fin k) : probe m a = finSumFinEquiv (inr (finSumFinEquiv (inr a))) := rfl
  cases j with
  | inl j => simp only [Pulse.view,r,Equiv.apply_eq_iff_eq]; simp
  | inr j =>
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective j
    simp only [Pulse.view,Sum.elim_inr,bind_val,Trial.splitIndex_val,Equiv.symm_apply_apply]
    cases a <;> simp only [Pulse.view,r,Equiv.apply_eq_iff_eq,Sum.inr.injEq] <;>
      simp [touches,Pulse.read,bit]

theorem watches_time (F : Jobs V K k) (z : V) (i : Fin (GridSize m k)) :
    (watches F z i).time ≤ 44 := by
  have x := Trial.splitIndex_time i
  rw [watches,bind_time]
  cases (Trial.splitIndex i).val with
  | inl j => simp only [Pulse.view,Sum.elim_inl,ref_time]; omega
  | inr j =>
    have y := Trial.splitIndex_time j
    simp only [Pulse.view,Sum.elim_inr,bind_time]
    cases (Trial.splitIndex j).val <;>
      simp only [Sum.elim_inl,Sum.elim_inr,touches,bind_time,Pulse.read,bit,ref_time] <;> omega

theorem neighbor_val (F : Jobs V K k) (D : Finset (Fin m)) (s : Traverse.Entry V K)
    (i : Fin (GridSize m k)) :
    (neighbor F D s i).val ↔
      Trial.top F D i ∨ ∃ α : Fin k, s.origin ∈ (F α).item.scope ∧ i = probe m α := by
  have z (j : Fin m) : (bit D j).val ↔ j ∈ D := by simp [bit]
  rw [neighbor,bind_val,Trial.combine_val z (Trial.globalBit_val F),test_val]
  simp [Trial.top,watches_val]

theorem neighbor_time (F : Jobs V K k) (D : Finset (Fin m)) (s : Traverse.Entry V K)
    (i : Fin (GridSize m k)) : (neighbor F D s i).time ≤ 100 := by
  have d := Trial.combine_time (l:=bit D) (fun _ => by change 3 ≤ 32; decide : ∀ i, (bit D i).time ≤ 32)
    (Trial.globalBit_time F) i
  have p := watches_time F s.origin i
  simp only [neighbor,bind_time,test_time,ref_val,ref_time]; split <;> omega

end
end FastLDMI.Tier.Visible
