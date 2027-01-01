import FastLDMI.TS2.Clock.Update

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Clock

open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a b c n m l d r D C : ℕ} {δ : MM.Bank}

variable {E : ℕ} {Q : Msg a K} {U : Edits a K} {G : Surface a K}

abbrev Job (T : Type) (a : ℕ) (K : Type) := T × Msg a K
abbrev Queue (T : Type) (a : ℕ) (K : Type) := List (Job T a K)
abbrev Result (S : Type) (a : ℕ) (K : Type) := S × Edits a K
abbrev Machine (T S : Type) (a : ℕ) (K : Type) := T → Msg a K → S → Pulse (Result S a K)

variable {T S : Type}

def load (x : Job T a K) := 8*(x.2.length+1)
def mass (L : Queue T a K) := (L.map load).sum
def raw (L : Queue T a K) := L.flatMap Prod.snd

@[simp] theorem mass_nil : mass ([] : Queue T a K) = 0 := rfl
@[simp] theorem mass_cons (x : Job T a K) (L : Queue T a K) :
    mass (x::L) = load x + mass L := by simp [mass]

theorem mass_append (L M : Queue T a K) : mass (L++M) = mass L + mass M := by simp [mass]
theorem raw_append (L M : Queue T a K) : raw (L++M) = raw L ++ raw M := by simp [raw]
theorem size (L : Queue T a K) : L.length+(raw L).length ≤ mass L := by
  induction L with
  | nil => simp [raw]
  | cons x L ih =>
    simp only [raw] at ih
    simp only [raw,List.flatMap_cons,List.length_append,List.length_cons,mass_cons,load]
    omega

def changes (view : S → Surface a K) (x y : S) (n : ℕ) (r : Result S a K) :=
  r.1 = y ∧ view y = view x + delta r.2 ∧ r.2.length ≤ n

def Single (op : Machine T S a K) (view : S → Surface a K) (j : Job T a K) (x y : S)
    (c : ℕ) :=
  (op j.1 (replies (view x) j.2) x).Ensures (changes view x y (load j)) c

inductive Trace (op : Machine T S a K) (view : S → Surface a K) :
    Queue T a K → S → S → ℕ → Prop where
  | nil (x : S) (c : ℕ) : Trace op view [] x x c
  | cons {L : Queue T a K} {j : Job T a K} {x y z : S} {c d n : ℕ}
      (s : Single op view j x y c) (t : Trace op view L y z d) (p : c+d ≤ n) :
      Trace op view (j::L) x z n

end Clock

end
end FastLDMI.TS2
