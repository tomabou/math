import FastLDMI.Global.Delivery.Screen

/-! # Reading each sparse special core and its delayed corrections -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}
variable [DecidableEq K] {g : Tag} {H : List Tag} {Z : Matrix V W K}
    (cfg : Config T K v w M m β γ R S) (ok : Suitable M R γ S l)
    (target : Common l C) (pivot : t ∈ l) (cols : n = C.card) (nz : 0 < n)
    (small : n ≤ a)
variable {Y : Finset V} {X : Matrix V W K}

/-- A column is a strided view with one fixed index.  The core accesses an
individual scalar at a time, through this view. -/
def evaluate (w : Axis W) (s : Stage V K) (X : Matrix V W K) :=
  tab w (fun j => do
    let x ← Pulse.read Xᵀ j
    let core ← ref s.core
    core x)

def writeAt (w : Axis W) (u : W → Signal V K) (i : V) (X : Matrix V W K) := do
  let x ← tab w (fun j => do
    let r ← Pulse.read u j
    let z ← Pulse.fst r
    Pulse.read z i)
  let A ← put (V:=V) (A:=W → K) X i x
  ref (Matrix.of A)

def fill (w : Axis W) (s : Stage V K) (u : W → Signal V K) (X : Matrix V W K) := do
  let keys ← ref s.keys
  roll keys ref X (writeAt w u)

def send (w : Axis W) (u : W → Signal V K) (d : Heavy.Band V K) := do
  let k ← ref d.key
  let a ← tab w (fun j => do
    let r ← Pulse.read u j
    let z ← Pulse.snd r
    Pulse.read z k)
  Pulse.join d a

def shots (w : Axis W) (s : Stage V K) (u : W → Signal V K) := do
  let b ← ref s.bands
  roll b (send w u) [] Pulse.cons

def leaf (w : Axis W) (s : Stage V K) (X : Matrix V W K) := do
  let v ← evaluate w s X
  let B ← fill w s v X
  let P ← shots w s v
  Pulse.join B P

theorem fill_at (w : Axis W) (s : Stage V K) (q : W → Signal V K) (X : Matrix V W K)
    (i : V) (j : W) :
    (fill w s q X).val i j = if i ∈ s.keys then (q j).1 i else X i j := by
  simp only [fill,bind_val,ref_val,roll_val]
  induction s.keys with
  | nil => simp
  | cons k l ih =>
    rw [List.foldr_cons]
    change (Function.update (β:=fun _ : V => W → K) _ k (fun j => (q j).1 k)) i j = _
    by_cases c : i = k
    · subst i; simp
    rw [Function.update_of_ne c]
    simpa [c] using ih

theorem shots_at (w : Axis W) (s : Stage V K) (q : W → Signal V K) :
    (shots w s q).val = s.bands.map fun d => (d,fun j => (q j).2 d.key) := by
  simp only [shots,bind_val,ref_val,roll_val]
  induction s.bands with
  | nil => rfl
  | cons d l ih => rw [List.foldr_cons,List.map_cons,← ih]; rfl

theorem leaf_val (w : Axis W) (h : Cheap γ S s) (x : Agrees (zone [s] Y) X A) :
    Middle [s] X A (leaf w s X).val := by
  have k (i : V) : i ∈ scope [s] ↔ i ∈ s.keys := by simp [scope,shifts]
  have h' (j : W) := h.direct (X.col j) (A.col j) (fun i p =>
    x i (subset_middle _ _ ((k _).mpr p)) j)
  simp only [leaf,bind_val,Pulse.join,Middle,Agrees]
  refine ⟨?_,?_,?_⟩
  · intro i p j
    rw [fill_at,if_pos ((k _).mp p),result,result,Stage.image,of_apply,if_pos ((k _).mp p)]
    exact (h' j).1 _ ((k _).mp p)
  · intro i p j
    rw [fill_at,if_neg (fun a => p ((k _).mpr a))]
  rw [shots_at,generated,generated,List.append_nil,Stage.emit]
  apply List.map_congr_left
  intro d p
  congr 1
  exact funext fun j => (h' j).2 _ p

end
end FastLDMI.Global.Delivery
