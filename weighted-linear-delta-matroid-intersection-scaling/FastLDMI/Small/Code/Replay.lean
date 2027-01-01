import FastLDMI.Small.Code.Trial
import FastLDMI.Pulse.Left

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}
variable {b : Bed V K} {v : Axis V}


variable [DecidableEq K] {o : V → V → Pulse K}

def shear (v : Axis V) (d : Decision V K) (o : V → V → Pulse K) (i j : V) := do
  let k ← read d.group j
  let x ← o i j
  let y ← o i k
  let a ← Grove.Code.rate v d j
  let z ← fmul a y
  fsub x z

theorem shear_val (v : Axis V) (d : Decision V K) (a : ∀ i j, (o i j).val = L i j) (i j : V) :
    (shear v d o i j).val = (L * d.back) i j := by
  simp only [shear,bind_val,Pulse.read,Grove.Code.rate_val,fmul,fsub,a]
  change _ = (L i ᵥ* d.back) j
  rw [← Grove.Code.resolve_val v d (L i)]
  simp only [Grove.Code.resolve,bind_val,tab_val,Pulse.read,Grove.Code.rate_val,fmul,fsub]

theorem shear_le (v : Axis V) (d : Decision V K) (a : ∀ i j, (o i j).time ≤ n) (i j : V) :
    (shear v d o i j).time ≤ 2*n+28 := by
  simp only [shear,bind_time,Pulse.read,fmul,fsub]
  have := a i j
  have := a i (d.group j)
  have := Grove.Code.rate_le v d j
  omega

def round (v : Axis V) (C : Finset V) (A : Matrix V V K) (g : Leap.Entry V K) := do
  let b ← ref g.result
  let d ← ref b.climb
  let e ← ref b.descend
  let h ← ref b.remove
  slab v v C C (shear v h (shear v e (shear v d (cell A))))

theorem round_val (v : Axis V) (C : Finset V) (A : Matrix V V K) (g : Leap.Entry V K) :
    (round v C A g).val = applyOne C g.result A := by
  simp only [round,bind_val,ref_val]
  apply square_val
  intro i _ j _
  rw [shear_val _ _ (shear_val _ _ (shear_val _ _ (cell_val A))),motion,
    ← Matrix.mul_assoc,← Matrix.mul_assoc]

theorem round_time (v : Axis V) (C : Finset V) (A : Matrix V V K) (g : Leap.Entry V K) :
    (round v C A g).time ≤ 460*extent v C := by
  simp only [round,bind_time,ref_time,ref_val]
  have h (a b c : Decision V K) := square_time v C
    (o:=shear v c (shear v b (shear v a (cell A)))) (n:=252)
    (fun i _ j _ => (shear_le v c (shear_le v b (shear_le v a
      (n:=7) (o:=cell A) (fun _ _ => le_rfl))) i j).trans (by decide))
  have := h g.result.climb g.result.descend g.result.remove
  unfold extent at *
  omega

def trace (v : Axis V) (C : Finset V) (A : Matrix V V K) (t : List (Leap.Entry V K)) :=
  walk (round v C) A t

theorem trace_val (v : Axis V) (C : Finset V) (A : Matrix V V K) (t : List (Leap.Entry V K)) :
    (trace v C A t).val = series C A t := by
  simp only [trace,walk_val,round_val,series]

theorem trace_le (v : Axis V) (C : Finset V) (A : Matrix V V K) (t : List (Leap.Entry V K)) :
    (trace v C A t).time ≤ 3+470*extent v C*t.length := by
  apply (walk_le (round_time v C) A t).trans
  rw [mul_comm _ t.length]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by unfold extent; omega)) _


end
end FastLDMI.Small.Code
