import FastLDMI.Tier.Expose.Output

/-! # Reading the immutable bottom store and the complete interaction matrix -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


open Pulse Material

def unpack (e : V ≃ Fin n) (X : Stream.Square K n m) (i j : V) := do
  let p ← ref (e : V → Fin n)
  let a ← Pulse.read p i
  let b ← Pulse.read p j
  let x ← ref (Fin.castAdd (m+m) a)
  let y ← ref (Fin.castAdd (m+m) b)
  let t ← Pulse.cell X x y
  fneg t

def readSquare (v : Axis V) (z : Stream.Report V K v.len) := do
  let e ← ref z.axis
  let X ← ref z.matrix
  fill v v (unpack e X)

theorem square_val (v : Axis V) (z : Stream.Report V K v.len) :
    (readSquare v z).val = (-Frontier.core (Pending.decode z.matrix)).submatrix z.axis z.axis :=
  rfl

theorem square_cost (v : Axis V) (z : Stream.Report V K v.len) :
    (readSquare v z).time ≤ 10+v.len*(8+v.len*30) := by
  have t := fill_time v v (p:=unpack z.axis z.matrix) (n:=26) (fun _ _ => by change 24 ≤ 26; decide)
  simp only [readSquare,bind_time,ref_time,ref_val];linarith

def reset (v : Axis V) (x : Traverse.State V K) := do
  let p ← ref x.toStripe
  let g ← ref p.m
  let q ← ref p.q
  let c ← ref p.nodes
  let B ← fill v v (fun _ _ => ref (0:K))
  let y ← ref (Bed.mk g q B)
  ref (Store.mk y c)

theorem reset_val (v : Axis V) (x : Traverse.State V K) :
    (reset v x).val = blank x := rfl

theorem reset_cost (v : Axis V) (x : Traverse.State V K) :
    (reset v x).time ≤ 18+v.len*(8+v.len*5) := by
  have t := fill_time v v (p:=fun _ _ => ref (0:K)) (n:=1) (fun _ _ => le_rfl)
  simp only [reset,bind_time,ref_time];linarith

variable [DecidableEq K]

def uncover (v : Axis V) (g : MM.Kernels) (s : ℕ) (Y : Bin V K) (u : Store V K) := do
  let d ← ref g.menu
  let k ← ref (0:ℕ)
  let y ← ref (some (s:ℤ))
  let t ← ref (Policy.mk k y)
  Stream.expand v d s t u Y

theorem uncover_val (v : Axis V) (g : MM.Kernels) (s : ℕ) (Y : Bin V K) (u : Store V K) :
    (uncover v g s Y u).val = (Stream.expand v g.menu s (policy s) u Y).val := rfl

theorem uncover_time (v : Axis V) (g : MM.Kernels) (s : ℕ) (Y : Bin V K) (u : Store V K) :
    (uncover v g s Y u).time = (Stream.expand v g.menu s (policy s) u Y).time + 8 := by
  simp only [uncover,bind_time,ref_time,ref_val,policy];omega
end
end FastLDMI.Tier.Expose
