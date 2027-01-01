import FastLDMI.TS2.Flat.Survey

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Flat

open TF Dag
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le
  test test_val test_time)
open Star (unitVec)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u v w : Finset V}
    {d : Axis V} {f g r : V → K} {i j : V} {a b c : K} {n k l m o : ℕ}
    {X Y : Site V K} {P Q : List (Site V K)} {E : Engine V K} {F : Book V K n}

variable [DecidableEq K] {H : Fin n → List V} {Z y : List V} {R : List (List V)}

variable {L : List (Line V K)} {x : Line V K} {T : List V}

variable {J : Api V K}

def get : ℕ → List (List V) → Pulse (List V)
  | 0, R => do
    let _ ← ref true
    Pulse.inspect R (fun _ => ref []) (fun x _ => ref x)
  | i+1, R => do
    let _ ← ref false
    let _ ← ref i
    Pulse.inspect R (fun _ => ref []) (fun _ Y => get i Y)

theorem get_val (i : ℕ) (R : List (List V)) :
    (get i R).val = R[i]?.getD [] := by
  induction i generalizing R with
  | zero => cases R <;> rfl
  | succ i ih =>
    cases R with
    | nil => rfl
    | cons x R => exact ih R

theorem get_time (i : ℕ) (R : List (List V)) : (get i R).time ≤ 8*(i+1) := by
  induction i generalizing R with
  | zero =>
    cases R <;> simp only [get,bind_time,ref_time,Pulse.inspect] <;> omega
  | succ i ih =>
    cases R with
    | nil =>
      simp only [get,bind_time,ref_time,Pulse.inspect];omega
    | cons x R =>
      specialize ih R
      rw [get]
      simp only [bind_time,ref_time,Pulse.inspect]
      omega

theorem found (i : ℕ) (R : List (List V)) :
    (get i R).val = [] ∨ (get i R).val ∈ R := by
  rw [get_val]
  by_cases a : i < R.length
  · rw [List.getElem?_eq_getElem a];exact Or.inr (List.getElem_mem _)
  simp [List.getElem?_eq_none (le_of_not_gt a)]

theorem Cards.contains (z : Cards h B f R) (y : Z ∈ R) :
    ∃ i : Fin (Fintype.card V), (get i.val R).val = Z := by
  obtain ⟨i,m,rfl⟩ := List.mem_iff_getElem.mp y
  exact ⟨⟨i,m.trans_le z.count⟩,by rw [get_val];simp [m]⟩

theorem Cards.len (z : Cards h B f R) (i : ℕ) : (get i R).val.length ≤ Fintype.card V := by
  rcases found i R with a|a
  · simp [a]
  rw [← List.toFinset_card_of_nodup (z.legal _ a).1]
  exact card_le_univ _

end Flat

end
end FastLDMI.TS2
