import NR15.Root.ScanRun

/-! The weighted majority query uses an explicit, duplicate-free list
of neighbors as the sample. Only a prefix is read. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Many
open NR53 NR15.Run Finset Engine RangeCheck
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I]

abbrev Sides (X : Type) := X × X
def side {X : Type} (z : Sides X) (c : Bool) := if c then z.1 else z.2
def put {X : Type} (z : Sides X) (c : Bool) (x : X) : Sides X :=
  if c then (x,z.2) else (z.1,x)

abbrev Block (F : Type) := Shape × Grid F
abbrev View (F : Type) := (Grid F × Mem Bool) × (Mem Stack × Mem ℕ) × Sides (Block F) × ℕ
abbrev Data (F : Type) := View F × Sides Bank
abbrev Call (F : Type) := Engine.Query (Data F)

def view (x : Call F) := x.1.1
def left (x : Call F) := x.2.1-1
def right (x : Call F) := x.2.2-1
def color (x : Call F) := (view x).1.2 (left x)
def sample (x : Call F) := (view x).2.1.1 (left x)
def read (x : Call F) (j : ℕ) :=
  ((view x).1.1 (right x) j / (view x).1.1 (left x) j,(view x).2.1.2 j)
def ballot (x : Call F) (k : ℕ) :=
  scan ((0:F),0) (fun j v => vote v (read x ((sample x).2 j))) k
def scale (x : Call F) := (ballot x (sample x).1).1

theorem paid_scale {ι : Type*} {T : ι → ℝ} (a : ι → Call F)
    (b : Budget T) (w : ∀ i, ((sample (a i)).1:ℝ) ≤ T i) :
    Paid F a (fun i => scale (a i)) T := by
  let f := fun v : (Call F × ℕ) × F × ℕ =>
    vote v.2 (read v.1.1 ((sample v.1.1).2 v.1.2))
  exact (payScan (n:=fun x => (sample x).1) (by circuit)
    (s:=fun _ => ((0:F),0)) (by circuit)
    (show Fixed F f by unfold f; circuit) b w).fst

theorem counts {x : Call F} {v : ℕ → I} {u : I → F} {w : I → ℕ} {k : ℕ}
    (d : ∀ j < k, read x ((sample x).2 j) = (u (v j),w (v j))) :
    ballot x k = tally w u ((List.range k).map v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show ballot x (k+1) = vote (ballot x k) (read x ((sample x).2 k)) from rfl,
      d k (Nat.lt_succ_self _),ih (fun i h => d i (by omega))]
    simp [tally,List.range_succ]

end NR15.Root.DNS.Many
