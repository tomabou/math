import FastLDMI.Platter.Multiply

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U]
    {P : Input V K} {L A B : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {e : U → V} {k : U}
    {Y : Badge.Info V K} {Z : V → Badge.Info V K} {H D : Finset V}
    {z : V → Spoke.Cell V K} {u : Record U K} {v : Axis V} {a : Axis U}
    {N M R γ b c t n f : ℕ} {ε : ℝ}
open Pulse MM.Schur Redo
variable {p : MM.Bank} {q : Arithmetic ε} {w : ℕ} {r : V ≃ Fin n}
    {Y' W : Badge.Info V K}

variable {z₀ : Spoke.Cell V K} {q₀ : V → ℤ}

def unit (v : Axis V) (j : V) (K : Type) [Field K] :=
  tab v fun i => do
    let u ← equal v j i
    test u (fun _ => ref (1:K)) (fun _ => ref 0)

theorem unit_ok (v : Axis V) (j : V) (K : Type) [Field K] :
    (unit v j K).Ensures (· = Star.unitVec K j) (4+v.len*11) := by
  constructor
  · ext i
    simp [unit,tab_val,equal,test_val,Star.delta]
  unfold unit
  apply tab_le (n:=7)
  intro i
  simp only [bind_time,equal,test_time,ref_time,ite_self];decide

def leadCell (e : U → V) (z : Spoke.Cell V K) (y : V → K) (w : ℤ) (i : U) := do
  let j ← Pulse.read e i
  let q ← ref z.price
  let a ← Pulse.read q j
  let b ← intEq a w
  test b (fun _ => Pulse.read y j) (fun _ => ref 0)

theorem leadCell_ok (e : U → V) (z : Spoke.Cell V K) (y : V → K) (w : ℤ) (i : U) :
    (leadCell e z y w i).Ensures (· = if z.price (e i) = w then y (e i) else 0) 19 := by
  constructor
  · simp [leadCell,test_val,Pulse.read,intEq]
  simp only [leadCell,bind_time,ref_time,Pulse.read,intEq,test_time]
  split <;> decide

def pull (v : Axis V) (a : Axis U) (e : U → V) (q : V → ℤ) (z : Spoke.Cell V K) (j : U) := do
  let p ← Pulse.read e j
  let y ← unit v p K
  let f ← ref z.matrix
  let c ← f y
  let w ← Pulse.read q p
  tab a (leadCell e z c w)

theorem pull_ok (v : Axis V) (a : Axis U) (j : U)
    (t : Span (region All m h) e)
    (r : Badge.Solved P (region All m h) h q₀ L Y)
    (z : Spoke.Fits γ R (part univ m h) h Y z₀) :
    (pull v a e q₀ z₀ j).Ensures (· = fun i => Y.grade (e i) (e j))
      (20+v.len*11+a.len*23+Spoke.fee γ R*a.len) := by
  have b := unit_ok v (e j) K
  have l : Span (Isle.inside (part univ m h)) e := by rwa [members]
  have w := z.matrix (Star.unitVec K (e j))
  rw [← Spoke.length a l] at w
  unfold pull
  apply Ensures.mono
  · apply after_time (le_refl 3)
    apply Pulse.fixed b.1 b.2
    apply local_read
    apply w.then_do
    intro c y
    apply after_time (le_refl 3)
    refine ⟨funext fun i => ?_,tab_le a (n:=19) (fun i => (leadCell_ok ..).2)⟩
    change (leadCell e z₀ c (q₀ (e j)) i).val = (Y.grade.submatrix e e) i j
    rw [(leadCell_ok ..).1,z.price _ (l.mem i),y.1 _ (l.mem i),← (r.grading t).leading,lead_apply]
    simp only [mulVec,Star.dot_unit,Pi.neg_apply,Function.comp_apply,neg_inj,submatrix_apply]
  omega

def original (v : Axis V) (a : Axis U) (e : U → V) (q : V → ℤ) (z : Spoke.Cell V K) := do
  let c ← tab a (pull v a e q z)
  let g ← ref (Matrix.of c)
  flip a a g

theorem original_ok (v : Axis V) (a : Axis U)
    (t : Span (region All m h) e)
    (r : Badge.Solved P (region All m h) h q₀ L Y)
    (z : Spoke.Fits γ R (part univ m h) h Y z₀) :
    (original v a e q₀ z₀).Ensures (· = Y.grade.submatrix e e)
      (13+a.len*(32+v.len*11+a.len*34+Spoke.fee γ R*a.len)) := by
  have p := pull_ok v a (t:=t) (r:=r) (z:=z)
  constructor
  · ext i j; exact congrFun (p j).1 i
  have q := tab_le a fun j => (p j).2
  unfold original
  simp only [bind_time,ref_time]
  apply (Nat.add_le_add (Nat.add_le_add_right q _) (Nat.add_le_add (le_refl _) (flip_time ..))).trans
  ring_nf
  omega

end
end FastLDMI.Platter
