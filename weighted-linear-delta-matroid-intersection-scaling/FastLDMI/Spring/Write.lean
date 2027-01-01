import FastLDMI.Spring.Step

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Spring
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}

variable {H₁ H₂ H₃ : Matrix V V K} {p₀ : V} {r : List (Event V K)} 
open Brook

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


open Harbor
variable {p : ℕ} {is : List V} {u₁ u₂ : ℕ}

open Small.Code


def write (v : Axis V) (l : List V) (A : Matrix V V K) (o : Event V K) (r : List (Event V K)) := do
  let C ← ref o.scope
  let h ← ref o.hub
  let i ← Atlas.key v C h
  let f ← ref o.row
  let z ← tab v (Pulse.read f)
  let w ← walk (rowStep v l) z r
  let N ← Pulse.put A i w
  ref (Matrix.of N)

def trials (v : Axis V) (l : List V) : Matrix V V K → List (Event V K) → Pulse (Matrix V V K)
  | A, [] => do
    let _ ← ref false
    ref A
  | A, o::r => do
    let _ ← ref true
    let p ← ref o
    let s ← ref r
    let X ← write v l A p s
    trials v l X r

theorem write_val (w : Shear.ListOK E r) (v : Axis V) (o : Event V K)
    (A : Matrix V V K) :
    (write v (listing v E) A o r).val =
      A.updateRow (Harbor.index v o) (o.row ᵥ* Ridge.action false r) := by
  simp only [write,bind_val,ref_val,Atlas.key_val,tab_val,Pulse.read,next_row w,Pulse.put,
    Harbor.index]
  rfl

theorem write_le (v : Axis V) (l : List V)
    (A : Matrix V V K) (o : Event V K) (r : List (Event V K)) :
    (write v l A o r).time ≤ 100*(v.len+1) + r.length*(18+l.length*35) := by
  have d := walk_le (row_time (K:=K) v l) o.row r
  have t := tab_le v (p:=Pulse.read o.row) (n:=3) (fun _ => le_rfl)
  have e := Atlas.key_le v o.scope o.hub
  simp only [write,bind_time,bind_val,ref_val,ref_time,Pulse.put,tab_val]
  change (walk (rowStep v l) (fun i => (Pulse.read o.row i).val) r).time ≤
    3 + r.length*(11+l.length*35+7) at d
  linarith only [d,t,e,Nat.zero_le v.len]

theorem trials_val (w : Shear.ListOK E r) (v : Axis V) (X : Ink V K) :
    (trials v (listing v E) (X.2 * Ridge.action false r) r).val =
      (cascade v r X).2 := by
  induction r generalizing X with
  | nil => simp [trials,Ridge.action]
  | cons o r ih =>
    have t : Shear.ListOK E r := fun _ a => w _ (.tail _ a)
    rw [cons,← ih t,down_cons,← Matrix.mul_assoc,trials]
    simp only [bind_val,ref_val,write_val t,Harbor.load,move,updateRow_mul]


end
end FastLDMI.Spring
