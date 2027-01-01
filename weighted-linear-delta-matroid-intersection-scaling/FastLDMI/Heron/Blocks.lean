import FastLDMI.Heron.Descending
import FastLDMI.Pulse.Block

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Heron
open Global.Finder Arms Polar Star Crane Pulse
noncomputable section
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d e : Finset U} {l : List U}
variable {r : Fin l.length → U} {t : Plan S h l r} {y z : Fin l.length} {u v : Finset (V l)}
variable {M : List (V l)} {c : Crown S h l M} {b : V l}
attribute [local instance 2000] instBEqOfDecidableEq
variable {R : List (V l)} {D : Axis (V l)} {w₀ : Axis U} {n : ℕ}


/-- A two-segment array has one directory entry per summand. A tagged index
selects the segment and the offset. Only the pair of segment references is
allocated, and each subsequent read is still an indexed single-cell access. -/
def directory {I J X : Type} (a : I → X) (b : J → X) := do
  let p ← Pulse.join a b
  ref (Sum.elim p.1 p.2)

theorem directory_time {I J X : Type} (a : I → X) (b : J → X) :
    (directory a b).time = 6 := rfl

def extend (w₀ : Axis U) (l : List U) (r : Fin l.length → U)
    (B : Matrix U U K) (i : U) := do
  let a ← Pulse.read B i
  let b ← tab (Quay.fin l.length) fun y => do
    let j ← Pulse.read r y
    let s ← equal w₀ i j
    test s (fun _ => ref (1:K)) (fun _ => ref 0)
  directory a b

def bottom (w₀ : Axis U) (D : Axis (V l)) (r : Fin l.length → U)
    (y : Fin l.length) : Pulse (V l → K) := do
  let j ← Pulse.read r y
  tab D fun b => Pulse.view b
    (fun i => do
      let s ← equal w₀ i j
      test s (fun _ => fneg 1) (fun _ => ref 0))
    (fun _ => ref 0)

/-- The preexisting square block is never traversed or copied. -/
def enlarge (w₀ : Axis U) (D : Axis (V l)) (r : Fin l.length → U) (B : Matrix U U K) := do
  let a ← tab w₀ (extend w₀ l r B)
  let b ← tab (Quay.fin l.length) (bottom (K:=K) w₀ D r)
  let c ← directory a b
  ref (Matrix.of c)

theorem enlarge_val (w₀ : Axis U) (D : Axis (V l)) (r : Fin l.length → U) (B : Matrix U U K) :
    (enlarge w₀ D r B).val = form l r B := by
  ext i j
  rcases i with i|y <;> rcases j with j|z <;>
    simp [enlarge,Crane.form,directory,tab_val,extend,bottom,Pulse.read,equal,Pulse.view,
      test_val,fneg,Pulse.join]

theorem extend_time (w₀ : Axis U) (l : List U) (r : Fin l.length → U) (B : Matrix U U K)
    (i : U) : (extend w₀ l r B i).time ≤ 15+l.length*15 := by
  unfold extend
  have a := fin_len l.length
  refine le_trans (block (n:=3) (m:=4 + (Quay.fin l.length).len * (11+4)+1+6) le_rfl ?_) (by rw [a];omega)
  intro a; refine block (tab_le _ (n:=11) ?_) (fun _ => le_rfl)
  intro y; simp [Pulse.read,equal,test_time]

theorem bottom_time (w₀ : Axis U) (D : Axis (V l)) (r : Fin l.length → U)
    (y : Fin l.length) : (bottom (K:=K) w₀ D r y).time ≤ 3 + 1 + (4+D.len*(12+4)) := by
  unfold bottom
  refine block (n:=3) le_rfl (fun j => tab_le D ?_)
  rintro (i|i) <;> simp [Pulse.view,equal,test_time,fneg]
  split <;> decide

theorem enlarge_time (w₀ : Axis U) (D : Axis (V l)) (r : Fin l.length → U)
    (B : Matrix U U K) :
    (enlarge w₀ D r B).time ≤
      18+w₀.len*(19+l.length*15)+l.length*(12+D.len*16) := by
  simp only [enlarge,bind_time,directory_time,ref_time]
  have a := tab_le w₀ (extend_time w₀ l r B)
  have b := tab_le (Quay.fin l.length) (bottom_time (K:=K) w₀ D r)
  rw [fin_len] at b
  ring_nf at a b ⊢
  omega

end
end FastLDMI.Heron
