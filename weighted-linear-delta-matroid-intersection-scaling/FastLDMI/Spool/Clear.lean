import FastLDMI.Parcel.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Spool
open Shear Pulse Parcel
noncomputable section
variable {V K W U α : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] [DecidableEq U]
  {C : Finset V} {i : W} {j : V} {A : Matrix V W K} {E : Matrix W V K}
  {a n d k t z m b h β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {G : MM.Kernels} {L : List (Term V W K)} {r : List W}
  {l : List V} {J : Fin a → V} {Y : Fin k → Term V W K}
  {q : V → ℤ}
variable {δ : V → K} {s : List (List V)} {u : Term V W K} {f g : ℤ → ℕ} {x y : ℤ}
variable {M D R p : ℕ}
variable {H : Matrix V W K} {o : V} {q' : V → ℤ} {c : W → K}
variable [DecidableEq K]

/-- Clearing one column leaves all other columns pending. -/
def cut (o : V) (u : Term V W K) : Term V W K := (u.1,Function.update u.2 o 0)

theorem clear_eff (o : V) (L : List (Term V W K)) (i : W) (j : V) :
    effects (L.map (cut o)) i j = if j = o then 0 else effects L i j := by
  induction L with
  | nil => simp
  | cons u L ih =>
    rw [List.map_cons,effects_cons,add_apply,ih,effects_cons,add_apply]
    by_cases h : j = o
    · simp [piece,cut,h]
    simp [piece,cut,h,Function.update_of_ne h]

theorem cleared (e : Spread q L f) (c : ∀ i, i ≠ o → q' i = q i) :
    Spread q' (L.map (cut o)) f := by
  induction e with
  | nil => exact .nil
  | cons r t ih =>
    apply Spread.cons _ ih
    intro i h
    by_cases a : i = o
    · simp [cut,a] at h
    rw [c i a]
    exact r i (by simpa [cut,Function.update_of_ne a] using h)

def erase (o : V) (L : List (Term V W K)) := roll L ref [] fun u l => do
  let c ← fst u
  let r ← snd u
  let t ← Pulse.put r o 0
  let z ← Pulse.join c t
  Pulse.cons z l

theorem erase_val (o : V) (L : List (Term V W K)) :
    (erase o L).val = L.map (cut o) := by
  rw [erase,roll_val]
  induction L with
  | nil => rfl
  | cons u L ih => exact congrArg (List.cons (cut o u)) ih

theorem erase_le (o : V) (L : List (Term V W K)) :
    (erase o L).time ≤ 3+L.length*28 :=
  roll_le (n:=1) (m:=21) _ _ _ (fun _ => le_rfl) (fun _ _ => le_rfl)

def applyOne (w : Axis W) (o : V) (u : Term V W K) (A : Matrix V W K) := do
  let g ← fst u
  let r ← snd u
  hit w g r o A

def applyAll (w : Axis W) (o : V) (A : Matrix V W K) (L : List (Term V W K)) :=
  roll L ref A (applyOne w o)

theorem applyAll_val (w : Axis W) (o : V) (A : Matrix V W K) (L : List (Term V W K))
    (j : V) (i : W) :
    (applyAll w o A L).val j i = A j i + if j = o then effects L i j else 0 := by
  induction L with
  | nil => simp [applyAll,roll]
  | cons u L ih =>
    change (hit w u.1 u.2 o (applyAll w o A L).val).val j i = _
    rw [hit_val,effects_cons,add_apply]
    by_cases e : j = o
    · subst j;rw [if_pos rfl,if_pos rfl,ih,if_pos rfl];simp only [piece,of_apply];abel
    rw [if_neg e,if_neg e,ih,if_neg e]

theorem applyAll_le (e : Spread q L f) (w : Axis W) (o : V) (A : Matrix V W K) :
    (applyAll w o A L).time ≤ 3+L.length*63+20*w.len*f (q o) := by
  induction e with
  | nil => simp [applyAll,roll]
  | @cons u L f x y r _ ih =>
    let B := (applyAll w o A L).val
    change 4+1+1+(applyAll w o A L).time+1+(2+1+(2+1+(hit w u.1 u.2 o B).time)) ≤ _
    rw [List.length_cons,Nat.succ_mul,Nat.mul_add]
    have t := hit_time w u.1 u.2 o B
    by_cases v : u.2 o ≠ 0
    · rw [if_pos v] at t
      rw [bill,if_pos (r _ v),mul_one]
      omega
    rw [if_neg v] at t
    omega


end
end FastLDMI.Spool
