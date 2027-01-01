import FastLDMI.Sift.Row

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Sift
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {R : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w' : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}


def light (v : Axis V) (w : Axis W) (C : Finset V) (g : Grove.Code.Result V K)
    (Z : Matrix V W K) := do
  let d ← ref g.climb
  let a ← sweep v w C d Z
  let e ← ref g.descend
  let b ← sweep v w C e a
  let r ← ref g.remove
  sweep v w C r b

theorem light_val (v : Axis V) (w : Axis W) (b : Fences C g) (Z : Matrix V W K) :
    (light v w C g Z).valᵀ = Zᵀ * Crest.mask C (motion g) := by
  simp only [light,bind_val,ref_val,sweep_val]
  rw [← b.masked,← Matrix.mul_assoc,← Matrix.mul_assoc]

theorem light_le (v : Axis V) (w : Axis W) (C : Finset V) (g : Grove.Code.Result V K)
    (Z : Matrix V W K) :
    (light v w C g Z).time ≤ 130*(v.len+1)+60*C.card*w.len := by
  exact (block (ref_time _).le fun _ => block (sweep_le ..) fun _ =>
    block (ref_time _).le fun _ => block (sweep_le ..) fun _ =>
    block (ref_time _).le fun _ => sweep_le ..).trans (by linarith [Nat.zero_le (C.card*w.len)])

def rest (v : Axis V) (C G : Finset V) :=
  Pulse.mask v fun i => do
    let c ← bit C i
    let g ← bit G i
    let r ← Pulse.neg g
    both c r

theorem rest_val (v : Axis V) (C G : Finset V) : (rest v C G).val = C \ G := by
  ext i
  simp only [rest,mask_val,Axis.mem_bits,bind_val,both_val,neg_val,bit,decide_eq_true_eq,mem_sdiff]

theorem rest_le (v : Axis V) (C G : Finset V) :
    (rest v C G).time ≤ 4+v.len*19 := by
  apply mask_le (n:=15)
  intro i
  simp only [bind_time,bit,Pulse.neg,Pulse.both,test_time,ref_time,ite_self]
  decide


end
end FastLDMI.Sift
