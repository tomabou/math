import FastLDMI.Global.Clay.Facing

/-! # Building the two side rectangles and sharing the zero block -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Clay
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K}  {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ}

    {Z : V → Spoke.Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}
    {ι : V → W} {d : List U} {D' : List (W → K)} {i' j' p : U} {F' : Matrix W V K}

/-- Split each row into entries addressed by the side list, and the
remaining entries. In the first loop, only the first segment is written,
once per position. The second segment shares the read-only row z.
All rows requiring a nonzero second segment are replaced by the second
loop. Thus no write touches an aliased scalar. -/
def corner (a : Axis U) (s : Slots U) (q : U → ℤ) (i : U)
    (ρ : U → W) (z : U → K) : List U → List (W → K) → Pulse (U → K)
  | [],_ => do
    let _ ← ref false
    ref z
  | _::_,[] => do
    let _ ← ref true
    let _ ← ref false
    ref z
  | j::d,y::l => do
    let _ ← ref true
    let _ ← ref true
    let j ← ref j
    let _ ← ref d
    let y ← ref y
    let _ ← ref l
    let r ← corner a s q i ρ z d l
    let t ← along a s q i j ρ y
    Pulse.put r j t

theorem corner_time (a : Axis U) (s : Slots U) (q : U → ℤ) (i : U)
    (ρ : U → W) (z : U → K) (d : List U) (D : List (W → K)) :
    (corner a s q i ρ z d D).time ≤ 5+d.length*66 := by
  induction d generalizing D with
  | nil => simp only [corner,bind_time,ref_time];omega
  | cons j d ih =>
    cases D with
    | nil => simp only [corner,bind_time,ref_time];omega
    | cons y l =>
      simp only [corner,bind_time,ref_time,ref_val,Pulse.put,List.length_cons,Nat.succ_mul]
      have := ih l
      have := along_time a s q i j ρ y
      omega

def sides (a : Axis U) (s : Slots U) (q : U → ℤ) (ρ : U → W)
    (R : U → U → K) : List U → List (W → K) → Pulse (U → U → K)
  | [],_ => do
    let _ ← ref false
    ref R
  | _::_,[] => do
    let _ ← ref true
    let _ ← ref false
    ref R
  | j::d,y::l => do
    let _ ← ref true
    let _ ← ref true
    let j ← ref j
    let _ ← ref d
    let y ← ref y
    let _ ← ref l
    let r ← sides a s q ρ R d l
    let t ← across a s q j ρ y
    Pulse.put r j t

theorem sides_time (a : Axis U) (s : Slots U) (q : U → ℤ) (ρ : U → W)
    (R : U → U → K) (d : List U) (D : List (W → K)) :
    (sides a s q ρ R d D).time ≤ 5+d.length*(22+a.len*55) := by
  induction d generalizing D with
  | nil => simp only [sides,bind_time,ref_time];omega
  | cons j d ih =>
    cases D with
    | nil => simp only [sides,bind_time,ref_time];omega
    | cons y l =>
      simp only [sides,bind_time,ref_time,ref_val,Pulse.put,List.length_cons,Nat.succ_mul]
      have := ih l
      have := across_time a s q j ρ y
      omega

def gather (a : Axis U) (s : Slots U) (q : U → ℤ) (ρ : U → W)
    (d : List U) (D : List (W → K)) := do
  let z ← tab a (fun _ => ref (0 : K))
  let R ← tab a fun i => corner a s q i ρ z d D
  let Y ← sides a s q ρ R d D
  ref (Matrix.of Y)

theorem gather_time (a : Axis U) (s : Slots U) (q : U → ℤ) (ρ : U → W)
    (d : List U) (D : List (W → K)) :
    (gather a s q ρ d D).time ≤ 121*(a.len+1)*(d.length+1) := by
  unfold gather
  have z := tab_le a (p:=fun _ => ref (0 : K)) (n:=1) (fun _ => le_rfl)
  have r := tab_le a (fun i => corner_time a s q i ρ
    (tab a (fun _ => ref (0 : K))).val d D)
  have v := sides_time a s q ρ
    (tab a fun i => corner a s q i ρ (tab a (fun _ => ref (0 : K))).val d D).val d D
  simp only [bind_time,ref_time];linarith

end
end FastLDMI.Global.Clay
