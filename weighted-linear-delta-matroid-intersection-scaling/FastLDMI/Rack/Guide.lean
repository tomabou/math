import FastLDMI.Rack.Line
import FastLDMI.Pulse.Steps
import FastLDMI.Hunt.Count

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Rack
open Pulse
noncomputable section
variable {V K U : Type} [DecidableEq V] {n k t : ℕ} {C J : Finset V} {l : List V} {i j h : V}

structure Guide (V : Type) where
  len : ℕ
  keys : Fin len → V
  slot : V → Fin (len+1)

structure Lists (g : Guide V) (J : Finset V) : Prop where
  length : g.len = J.card
  member : ∀ i, g.keys i ∈ J
  good : ∀ i ∈ J, ∃ j : Fin g.len, g.slot i = j.castSucc ∧ g.keys j = i
  missing : ∀ i ∉ J, g.slot i = Fin.last g.len

def label (y : Fin k → V) (i : Fin k) (x : V → Fin (k+1)) := do
  let j ← read y i
  put x j i.castSucc

def number (v : Axis V) (k : ℕ) (y : Fin k → V) := do
  let x ← tab v (fun _ => ref (Fin.last k))
  steps x (label y) k le_rfl

theorem number_le (v : Axis V) (k : ℕ) (y : Fin k → V) :
    (number v k y).time ≤ 8+v.len*5+k*17 := by
  unfold number
  exact (block (tab_le v (n:=1) fun _ => le_rfl) fun x =>
    steps_le x (p:=label y) (n:=8) (fun _ _ => le_rfl) _).trans (by omega)

theorem number_val (v : Axis V) (y : Fin k → V) (j : V) :
    (∃ i : Fin k, (number v k y).val j = i.castSucc ∧ y i = j) ∨
      (number v k y).val j = Fin.last k ∧ ∀ i, y i ≠ j := by
  let R := fun t (x : V → Fin (k+1)) =>
    (∃ i : Fin k, x j = i.castSucc ∧ y i = j) ∨ x j = Fin.last k ∧ ∀ i, i.val < t → y i ≠ j
  have z : R 0 (fun _ => Fin.last k) := .inr ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have a (i : Fin k) x (p : R i x) : R (i.val+1) (label y i x).val := by
    simp only [R,label,bind_val,Pulse.read,put]
    by_cases h : y i = j
    · left; exact ⟨i,by rw [h,Function.update_self],h⟩
    rw [Function.update_of_ne (Ne.symm h)]
    rcases p with e|⟨e,w⟩
    · exact .inl e
    refine .inr ⟨e,fun b f => ?_⟩
    by_cases r : b = i
    · subst b; exact h
    exact w _ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ f) (fun n => r (Fin.ext n)))
  have r := steps_induction (fun _ => Fin.last k) (label y) R z a (le_refl k)
  rcases r with p|⟨p,b⟩
  · exact .inl p
  exact .inr ⟨p,fun i => b i i.isLt⟩

def build (v : Axis V) (J : Finset V) := do
  let l ← collect v J
  let x ← vector l
  let _ ← ref l.length
  let g ← number v l.length x
  ref (Guide.mk l.length x g)

theorem lists [Fintype V] (v : Axis V) (J : Finset V) : Lists (build v J).val J := by
  have u := Hunt.Code.order_collect v J
  let l := (collect v J).val
  simp only [build,bind_val,vector_val,ref_val]
  have m (i : Fin l.length) : l.get i ∈ J := (u.mem _).mp (List.get_mem ..)
  refine ⟨u.length,m,?_,?_⟩
  · intro j p
    obtain ⟨i,h⟩ := List.mem_iff_get.mp ((u.mem j).mpr p)
    exact (number_val v l.get j).resolve_right fun e => e.2 i h
  intro j p
  exact ((number_val v l.get j).resolve_left (fun ⟨i,_,e⟩ => p (e ▸ m i))).1

theorem build_le (v : Axis V) (J : Finset V) : (build v J).time ≤ 64*(v.len+1) := by
  have h := collect_le v J
  let l := (collect v J).val
  have t : l.length ≤ v.len := by
    unfold l; rw [collect_val]; exact List.length_filter_le _ _
  simp only [build,bind_time,vector_time,vector_val,ref_time]
  have a := number_le v l.length l.get
  dsimp [l] at a t; omega


end
end FastLDMI.Rack
