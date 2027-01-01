import FastLDMI.External.Drive

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.External
open Arbor Polar Isle Unroll Small Shear Batched Pulse Small.Code
noncomputable section
variable {V K W U : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  {C D : Finset V} {P Q : Input V K} {h i j : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {r s : List (Event V K)}
  {t n B c k β : ℕ} {e : U → V} {φ : Finset V → Bool} {m : V → V}
  {A : Matrix V W K} {E F H : Matrix W V K} {b : Bool}
  {v : Axis V} {w : Axis W} {G : MM.Kernels} {p : Packet V W K}
  {o : W → V → Pulse K}

theorem flush_ok (u : Rate v w G K C D n β) (g : D.card^4 ≤ C.card)
    (y : Completed C D c L A p) (h : Borderless (inside C) L) (d : Same C Aᵀ E) :
    (flush G v w C C.card.sqrt p).Ensures (Acts C E L)
      (87000 * unit c β n C D) := by
  have a := u.fuel.thin _ u.size.positive u.size.budget
  constructor
  · apply finish y.done h d
    intro i j p₀
    simp only [flush,bind_val,fst,snd]
    rw [accumulate_val a _ _ _ _ _ p₀,display_val v w C _ _ j p₀]
  simp only [flush,bind_time,fst,snd]
  have b := thin_le u.fuel u.size g y.wide y.thin (display v w C p.1).val
  have r : 85000*(c+1)*β*n*C.card*D.card = 85000 * unit c β n C D := by
    unfold unit;ring
  rw [r] at b
  have := u.readout c p.1
  have := u.pos c
  omega

def action (G : MM.Kernels) (v : Axis V) (w : Axis W) (C D : Finset V)
    (s r : List (Event V K)) (k t d : ℕ) (b : Bool) (E : Matrix W V K) := do
  let A ← turn v w C E
  let p ← take v w C D s r k t b A
  flush G v w C d p

theorem action_ok (u : Rate v w G K C D n β) (g : D.card^4 ≤ C.card)
    (j : Enabled C D s r c) (b : Bool) (E : Matrix W V K) :
    (action G v w C D s r (3*(c*D.card)) (Armed.threshold C.card D.card) C.card.sqrt b E).Ensures
      (Acts C E (transport b (Shade.mask D s c) r)) (105000*unit c β n C D) := by
  unfold action
  apply Ensures.mono (n:=1500*unit c β n C D+1+
    (16000*unit c β n C D+1+87000*unit c β n C D))
  · apply after_time (u.importRows c E)
    exact (take_ok u j b _).then_do fun _ y =>
      flush_ok u g y (j.border b) (turn_val v w C E)
  have := u.pos c;omega


end
end FastLDMI.External
