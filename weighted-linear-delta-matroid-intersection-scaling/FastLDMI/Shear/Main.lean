import FastLDMI.Shear.Drive

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Shear
open Arbor Polar Unroll Isle Small Shade Veil
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D J : Finset V} {P Q : Input V K} {i j h : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {o : Event V K} {r s : List (Event V K)}
  {X Y : Stripe V K} {t n B c k : ℕ} {f : V → K} {φ : Finset V → Bool} 
  {A : Matrix V W K} {E : Matrix W V K} {l : List V} {b : Bool}
open Pulse
variable [DecidableEq K]
open Small.Code
variable {p : Packet V W K}

structure Size (v : Axis V) (w : Axis W) (C D : Finset V) (n : ℕ) : Prop where
  ground : v.len ≤ n
  rows : w.len ≤ 3*n
  local_size : C.card^2 ≤ 4*n
  few : D ⊆ C
  active : D.Nonempty

namespace Size
variable {v : Axis V} {w : Axis W} (u : Size v w C D n)
include u

theorem positive : 0 < C.card := card_pos.mpr (u.active.mono u.few)

theorem sub : C.card ≤ v.len := by rw [v.length_eq]; exact card_le_univ _

theorem budget : C.card ≤ n := u.sub.trans u.ground

theorem nontrivial : 1 ≤ n := le_trans u.positive u.budget

theorem cut_le : extent v C ≤ 6*n :=
  max_extent v u.ground u.sub u.local_size (u.active.mono u.few)
end Size

def Served (C D : Finset V) (c : ℕ) (S : Matrix V V K) (A : Matrix V W K)
    (p : Packet V W K) := Fits C A S p ∧ p.2.1.length ≤ (40+10*c)*D.card^3

theorem main {v : Axis V} {w : Axis W} (u : Size v w C D n) (a : s.length ≤ C.card)
    (g : ListOK C r) (q : r.length ≤ C.card)
    (h : Economy D (Shade.guard D s k) C.card c r) (b : Bool) (A : Matrix V W K) :
    (drive v w C D s k (Armed.threshold C.card D.card) b r A).Ensures
      (Served C D c (transport b (Shade.guard D s k) r) A)
      (16000*(c+1)*n*C.card*D.card) := by
  let t := Armed.threshold C.card D.card
  have e := Shear.ordered g b (Shade.guard D s k)
  obtain ⟨e₁,e₂,e₃⟩ := kept_cost b r D (Shade.guard D s k) t
  have p := card_pos.mpr u.active
  constructor
  · rw [drive_val]
    have z := correct v w u.few e.1 s k t b A
    rw [Result,e.2,e₃] at z
    exact ⟨z.1,z.2.trans h.large⟩
  refine (drive_le ..).trans (Nat.add_le_add_left (pass_time v w u.few e.1 a k t b A) _ |>.trans ?_)
  rw [e₁,e₂]
  have y := charge p u.positive u.cut_le u.rows q h.small
  have l : n ≤ (c+1)*n*C.card*D.card :=
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos c)).trans
      (Nat.le_mul_of_pos_right _ u.positive)).trans (Nat.le_mul_of_pos_right _ p)
  have := u.nontrivial
  have := u.budget
  have := u.ground
  rw [show 16000*(c+1)*n*C.card*D.card = 16000*((c+1)*n*C.card*D.card) from by ring]
  rw [show 15000*(c+1)*n*C.card*D.card = 15000*((c+1)*n*C.card*D.card) from by ring] at y
  unfold t at *
  omega


end
end FastLDMI.Shear
