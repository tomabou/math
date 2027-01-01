import FastLDMI.Global.Concrete.Lit

/-! # Installing initial columns by an address scan -/

open Finset LDMI Sum
namespace FastLDMI.Arms.TJ.Queue.Installed
open Dag Lane
noncomputable section
variable {A I V K : Type} [Fintype A] [LinearOrder A] [Fintype I] [LinearOrder I]
    [Field K] [DecidableEq K]

/-- The four arrays are viewed as one array of constant size records.
The symbolic row stores a reference and the axis address. -/
structure Cell (A I K : Type) where
  owner : Idx A I
  present : Bool
  code : Symbol (Idx A I) K
  lit : Bool

def record (p : A) (S : Finset I) (C : Board (Idx A I) K)
    (d : Axis (Idx A I)) (i : Idx A I) : Measured (Cell A I K) :=
  let t := signal C d i
  let bit := Sum.elim (fun _ => false) (fun j => decide (j ∈ S)) (ofLex i)
  ⟨⟨unify p i,bit,symbols C i,t.result⟩,
    -- Fetch the index, flags, physical or synthetic row descriptor and
    -- uniform color, install the term reference and store the first fields.
    steps [.read,.read,.jump,.write,.write,.read,.read,.jump,.write,.write,
      .read,.read,.add,.write,.write,.read,.read,.jump,.write,.write,
      .read,.read,.jump,.write,.write,.read,.read,.jump] +
    -- Store the activity bit and finish the record.
    steps [.read,.jump,.read,.read,.jump,.read,.write,.write,.write,.write] + t.time⟩

def table (p : A) (S : Finset I) (C : Board (Idx A I) K) (d : Axis (Idx A I)) :
    List (Idx A I) → Measured (Idx A I → Option (Cell A I K))
  | [] => ⟨fun _ => none,0⟩
  | i::is =>
    let u := table p S C d is
    let r := record p S C d i
    ⟨Function.update u.result i (some r.result),r.time + u.time⟩

omit [Fintype A] [Fintype I] in
theorem at_cell (p : A) (S : Finset I) (C : Board (Idx A I) K)
    (d : Axis (Idx A I)) (l : List (Idx A I)) (i : Idx A I) (h : i ∈ l) :
    (table p S C d l).result i = some (record p S C d i).result := by
  induction l with
  | nil => contradiction
  | cons j js ih =>
    rw [table]
    by_cases e : i = j
    · subst j; exact Function.update_self ..
    simp only [Function.update_of_ne e]
    exact ih ((List.mem_cons.mp h).resolve_left e)

theorem installed (π : A → V) (J : V → Board I K) (H : I → I → K)
    (d : Axis (Idx A I)) (p : A) (S : Finset I) (i : Idx A I) :
    let C := feed π J H
    (table p S C d d.indices).result i =
      some ⟨unify p i,decide (i ∈ push A S),symbols C i,decide (i ∈ lights C)⟩ := by
  dsimp only
  rw [at_cell _ _ _ _ _ _ (d.contains i)]
  simp only [record,signal_ok]
  induction i using Lane.cases with
  | u a => simp [src_push]
  | v i => simp [pos_push]

theorem table_time (p : A) (S : Finset I) (C : Board (Idx A I) K) (d : Axis (Idx A I)) :
    (table p S C d d.indices).time = d.len*38 + Fintype.card I*d.len*10 := by
  have t (l : List (Idx A I)) :
      (table p S C d l).time = l.length*38 + (l.map (fun i => (signal C d i).time)).sum := by
    induction l with
    | nil => rfl
    | cons i is ih =>
      simp only [table,record,ih,List.length_cons,List.map_cons,List.sum_cons,
        steps,List.length_nil,Nat.add_mul,one_mul]
      omega
  rw [t,signal_time]
  rfl

end
end FastLDMI.Arms.TJ.Queue.Installed
