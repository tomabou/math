import FastLDMI.Crag.Provided

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Crag
open Global.Finder Arms Polar Gale Shoal Reef
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j k p : U} {x y : U → K} {z : V} {g : V → K} {q : U → ℤ} {S : Slots U}
    {s t d : Finset V} {A X Y : Site V K} {N β b n : ℕ}

variable {C : Context U V K} {L : Ledger U V K} {P Z R : List (Ink U V K)}
    {e u : Ink U V K}


open Pulse
variable {E D : Type} {l : List E} {f : E → Pulse Bool} {v : E → Pulse D}

def either (x y : Bool) := test x (fun _ => ref true) (fun _ => ref y)

def any (l : List E) (f : E → Pulse Bool) := roll l f false either

theorem any_iff : (any l f).val ↔ ∃ i ∈ l, (f i).val := by
  induction l with
  | nil => simp [any,roll]
  | cons i l ih =>
    unfold any at *
    rw [roll]
    simp only [either,test_val,ref_val,List.exists_mem_cons]
    by_cases h : (f i).val <;> simp [h,ih]

theorem any_le (h : ∀ i, (f i).time ≤ b) :
    (any l f).time ≤ 3+l.length*(b+9) :=
  roll_le _ _ either h (m:=3) (fun i j => by simp [either,test_time])

def listed (l : List E) (v : E → Pulse D) := roll l v [] Pulse.cons

theorem listed_val :
    (listed l v).val = l.map fun i => (v i).val := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold listed at *
    rw [roll,List.map_cons];simp only [Pulse.cons,ih]

theorem listed_le (h : ∀ i, (v i).time ≤ b) :
    (listed l v).time ≤ 3+l.length*(b+11) :=
  roll_le _ _ Pulse.cons h (m:=5) (fun _ _ => le_rfl)

def retain (e : Bool × E) (l : List E) := test e.1 (fun _ => Pulse.cons e.2 l) (fun _ => ref l)

def selected (l : List E) (f : E → Pulse Bool) :=
  roll l (fun x => do let a ← f x; Pulse.join a x) [] retain

theorem selected_val :
    (selected l f).val = l.filter fun i => (f i).val := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold selected at *
    rw [roll,List.filter_cons]
    simp only [retain,test_val,bind_val,Pulse.cons,ih,ref_val]
    simp only [Pulse.join]

theorem selected_le (h : ∀ i, (f i).time ≤ b) :
    (selected l f).time ≤ 3+l.length*(b+18) := by
  exact roll_le _ _ retain (n:=b+5) (m:=7)
    (fun i => by simp only [bind_time,Pulse.join];have := h i;omega)
    (fun _ _ => by simp only [retain,test_time,Pulse.cons,ref_time];split <;> decide)


end
end FastLDMI.Crag
