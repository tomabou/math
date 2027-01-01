import FastLDMI.Dell.Product

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Dell
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V}  {Z : Matrix V W K} {ρ : List (Event V K)}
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


variable {kern : MM.Kernels} {z₀ : Answer V K} {d₀ : ℕ}



open Glen
variable {root : V} {tail : List (Event V K)} {top₀ : Event V K} {a₀ : Option V}

variable {a₁ a₂ : ℤ}

open Amber
variable {level rate : ℕ}


open Orchard
variable {w : Work V K} {seed : Store V K} {p₁ p₂ : Pulse (Family V K)}

variable [DecidableEq K]


variable {D₀ : Type}

def gatherField (v : Axis V) (m : V → V) (F : V → Store V K)
    (field : Store V K → Pulse (V → D₀)) :=
  tab v fun i => do
    let j ← Pulse.read m i
    let y ← Pulse.read F j
    let z ← field y
    Pulse.read z i

theorem gatherField_le (v : Axis V) (m : V → V) (F : V → Store V K)
    (field : Store V K → Pulse (V → D₀)) (s : ∀ y, (field y).time = 1) :
    (gatherField v m F field).time ≤ 4+v.len*(13+4) := by
  apply tab_le (n:=13)
  intro i
  simp only [bind_time,Pulse.read,s];decide

def paint (v : Axis V) (m : V → V) (A : Matrix V V K) := do
  let M ← tab v fun i => tab v fun j => do
    let k ← Pulse.read m i
    let h ← Pulse.read m j
    let b ← equal v k h
    test b (fun _ => ref 0) (fun _ => Pulse.cell A i j)
  ref (Matrix.of M)

theorem paint_val (v : Axis V) (m : V → V) (A : Matrix V V K) :
    (paint v m A).val = Matrix.of (fun i j => if m i = m j then 0 else A i j) := by
  ext i j
  simp only [paint,bind_val,ref_val,of_apply,tab_val,test_val,Pulse.read,equal,decide_eq_true_eq]
  rfl

theorem paint_le (v : Axis V) (m : V → V) (A : Matrix V V K) :
    (paint v m A).time ≤ 4+v.len*(4+v.len*(25+4)+4)+2 := by
  rw [paint,bind_time,ref_time]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply tab_le
  intro i
  apply tab_le
  intro j
  simp only [bind_time,Pulse.read,equal,test_time,ref_time,Pulse.cell_time]
  split <;> decide

def make (v : Axis V) (x : Store V K) (F : V → Store V K) (A : Matrix V V K) := do
  let m ← ref x.m
  let u ← gatherField v m F (fun y => ref y.m)
  let q ← gatherField v m F (fun y => ref y.q)
  let t ← gatherField v m F (fun y => ref y.nodes)
  let B ← paint v u A
  Grove.Code.assemble u q B t


end
end FastLDMI.Dell
