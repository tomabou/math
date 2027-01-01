import FastLDMI.Thaw.Pair

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Thaw
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
variable [DecidableEq K]

theorem insert_ok (v : Axis V) (A : Matrix V V K) (t : Legal C o)
    (L : List (Term V V K)) :
    actual A (insertRows v A o L).val = undo o (actual A L) := by
  have z : Legal o.scope o := { t with scope := Subset.rfl }
  ext i j
  simp only [insertRows,bind_val,ref_val,delta_val,Pulse.join,Pulse.cons,actual,effects_cons,
    add_apply,transpose_apply,Shear.piece,of_apply,someCells_val,eval_val,undo]
  by_cases a : i ∈ o.scope
  · by_cases b : j ∈ o.scope
    · simp only [a,b,if_true,and_self,actual,add_apply,transpose_apply];ring
    simp [a,b,z.zero false b]
  simp [a,z.zero false a]

def lower (r : List (Event V K)) (A : Matrix V V K) :=
  r.foldl (fun y o => undo o y) A

def pending (v : Axis V) (A : Matrix V V K) (r : List (Event V K)) :=
  roll r ref [] (insertRows v A)

theorem pending_count (v : Axis V) (A : Matrix V V K) (r : List (Event V K)) :
    (pending v A r).val.length = 2*r.length := by
  induction r with
  | nil => rfl
  | cons o r ih =>
    change (insertRows v A o (pending v A r).val).val.length = _
    rw [size,ih,List.length_cons,mul_add,mul_one]

theorem pending_ok (v : Axis V) (A : Matrix V V K) (t : ListOK C r) :
    actual A (pending v A r).val = lower r.reverse A := by
  induction r with
  | nil => simp [pending,actual,roll,lower]
  | cons o r ih =>
    change actual A (insertRows v A o (pending v A r).val).val = _
    rw [insert_ok v A (t _ (.head _)),ih (fun _ e => t _ (.tail _ e)),
      List.reverse_cons,lower,lower,List.foldl_append];rfl

theorem pending_le (v : Axis V) (A : Matrix V V K) (t : ListOK C r) (b : r.length ≤ h) :
    (pending v A r).time ≤ 3 + r.length * (51 + 42*v.len + 2*C.card*(11+2*h*26)) := by
  induction r with
  | nil => simp [pending,roll]
  | cons o r ih =>
    have g : r.length ≤ h := le_trans (Nat.le_succ _) b
    have x := ih (fun _ e => t _ (.tail _ e)) g
    have z := insert_le v A o (pending v A r).val
    rw [pending_count] at z
    have p := card_le_card (t _ (.head _)).scope
    have y : 2*o.scope.card*(11+2*r.length*26) ≤ 2*C.card*(11+2*h*26) := by gcongr
    change 4+1+1+(pending v A r).time+1+(insertRows v A o (pending v A r).val).time ≤ _
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem lower_off (t : ListOK C r) (A : Matrix V V K) (p : ¬ (i ∈ C ∧ j ∈ C)) :
    lower r A i j = A i j := by
  induction r generalizing A with
  | nil => rfl
  | cons o r ih =>
    have w := (t o (.head _)).scope
    change lower r (undo o A) i j = _
    rw [ih (fun _ e => t _ (.tail _ e))]
    exact off _ _ (fun y => p ⟨w y.1,w y.2⟩)

end
end FastLDMI.Thaw
