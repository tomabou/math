import FastLDMI.Crest.Main
import FastLDMI.Thaw.Rare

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


def revise (v : Axis V) (w : Axis W) (d : Decision V K) (Z : Matrix V W K)
    (i : V) := do
  let h ← read d.group i
  let a ← Grove.Code.rate v d i
  let r ← read Z i
  let s ← read Z h
  tab w fun j => do
    let b ← read r j
    let c ← read s j
    let t ← fmul a c
    fsub b t

def sweep (v : Axis V) (w : Axis W) (C : Finset V) (d : Decision V K)
    (Z : Matrix V W K) := do
  let a ← tab v fun i => do
    let c ← bit C i
    test c (fun _ => revise v w d Z i) (fun _ => read Z i)
  ref (Matrix.of a)

theorem sweep_val (v : Axis V) (w : Axis W) (C : Finset V) (d : Decision V K)
    (Z : Matrix V W K) : (sweep v w C d Z).valᵀ = Zᵀ * Crest.mask C d.back := by
  ext j i
  rw [apply_mask,transpose_apply]
  simp only [sweep,bind_val,tab_val,test_val,bit,decide_eq_true_eq,ref_val,of_apply]
  split
  · rw [Crest.back]
    simp only [revise,bind_val,tab_val,Grove.Code.rate_val,Pulse.read,fsub,fmul,transpose_apply]
  rfl

theorem revise_le (v : Axis V) (w : Axis W) (d : Decision V K)
    (Z : Matrix V W K) (i : V) :
    (revise v w d Z i).time ≤ 30 + w.len*19 := by
  exact (block (le_refl 3) fun _ => block (Grove.Code.rate_le ..) fun _ =>
    block (le_refl 3) fun _ => block (le_refl 3) fun _ =>
    tab_le _ (n:=15) fun _ => le_rfl).trans (by omega)

theorem sweep_le (v : Axis V) (w : Axis W) (C : Finset V) (d : Decision V K)
    (Z : Matrix V W K) :
    (sweep v w C d Z).time ≤ 6+40*v.len+19*C.card*w.len := by
  unfold sweep
  rw [bind_time,ref_time,Thaw.tab_sum]
  simp only [bind_time,bit,test_time,decide_eq_true_eq,Pulse.read]
  have t (i : V) : 3+1+(2+if i ∈ C then (revise v w d Z i).time else 3)
      ≤ 36 + if i ∈ C then w.len*19 else 0 := by
    have := revise_le v w d Z i
    split <;> omega
  have y := sum_le_sum (s:=univ) fun i _ => t i
  conv_rhs at y => rw [sum_add_distrib]
  rw [sum_const,nsmul_eq_mul,card_univ,← sum_filter,
    show univ.filter (fun i => i ∈ C) = C by ext; simp,
    sum_const,nsmul_eq_mul,← v.length_eq] at y
  simp only [Nat.cast_id] at y
  norm_num at y ⊢
  linarith only [y]


end
end FastLDMI.Sift
