import FastLDMI.Global.Slate.Index

/-! # Finite rows with a single stored extent -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

variable {V A : Type}

abbrev Table (v : Axis V) (A : Type) := V → Fin (v.len+1) → A

/-- Forget the values assigned by a total specification past the last
allocated column. This is a proof map between two representations. -/
def limit (v : Axis V) (g : Index V A) : Table v A :=
  fun i j => g i j.val

def row (n : ℕ) (x : A) : Pulse (Fin (n+1) → A) :=
  verified (plus n 1) (P := fun m => m = n+1) rfl fun m hm => do
    let z ← tab (Slate.fin m) fun _ => ref x
    ref (hm ▸ z)

def create (v : Axis V) (x : A) : Pulse (Table v A) :=
  tab v fun _ => row v.len x

theorem row_time (n : ℕ) (x : A) :
    (row n x).time = (emptyRow x n).time := rfl

theorem create_exact (v : Axis V) (x : A) :
    (create v x).val = limit v (Slate.empty v x).val ∧
    (create v x).time = (Slate.empty v x).time := by
  refine ⟨?_,rfl⟩
  funext i j
  change x = (if h : j.val < v.len+1 then x else x)
  split <;> rfl

theorem create_time [Fintype V] [DecidableEq V] (v : Axis V) (x : A) :
    (create v x).time ≤ 4+v.len*(19+v.len*5) := by
  rw [(create_exact v x).2]
  exact empty_time v x

end
end FastLDMI.Global.Slate.Rows

