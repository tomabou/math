import FastLDMI.External.Index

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

def short (G : MM.Kernels) (v : Axis V) (w : Axis W) (C D : Finset V) (a k c : ℕ)
    (m : V → V) (x y : Store V K) (M : Matrix V V K) (E : Matrix W V K) := do
  let t ← sq k
  let b ← scale c k
  let u ← scale b 3
  let z ← quotient a t
  let d ← root a
  let s ← tape v C a x
  let r ← tape v C a y
  thin G v w C D s r u z d m M E

theorem index_limit (u : Rate v w G K C D n β) (c : ℕ) :
    16+1+(1+10*D.card+1+(1+10*3+1+(20+C.card*(10*C.card+45)+1+
      (18+C.card*(20+40)+1)))) ≤ 300*unit c β n C D := by
  have h := u.size.budget
  have k := card_le_card u.size.few
  have t := u.size.local_size
  have x := u.wide c
  have a := u.pos c
  rw [Nat.mul_add C.card (10*C.card),← mul_assoc,mul_comm C.card 10,
    mul_assoc 10 C.card,← pow_two]
  omega

theorem short_ok (u : Rate v w G K C D n β) (d : D.card^4 ≤ C.card)
    (p : Given t c P Q C D h x L) (f : Solved t P Q C h x.q L (x.nodes h) z M)
    (b : History t (c*D.card) P Q D C h x.q L (x.nodes h) z M) (E : Matrix W V K) :
    (short G v w C D C.card D.card c P.mate x z.out z.rotation E).Ensures
      (Acts C E z.rotation) (252000*unit c β n C D) := by
  have q : Alt Q.mat := by rw [p.raise.mat];exact p.raise.alt
  have a₀ : 0 < D.card^2 := pow_pos (card_pos.mpr p.nonempty) _
  have e : c*D.card*3 = 3*(c*D.card) := mul_comm _ _
  let I := unit c β n C D
  unfold short
  apply Ensures.mono (n:=16+1+(1+10*D.card+1+(1+10*3+1+
    (20+C.card*(10*C.card+45)+1+(18+C.card*(20+40)+1+
      (750*I+1+(750*I+1+250000*I)))))))
  · apply Pulse.fixed (sq_val D.card) (sq_le _).le
    apply Pulse.fixed (scale_val c D.card) (scale_le ..).le
    apply Pulse.fixed ((scale_val _ _).trans e) (scale_le ..).le
    apply Pulse.fixed (quotient_val _ a₀) (quotient_le ..)
    apply Pulse.fixed (root_val C.card) (root_le C.card)
    apply (tape_ok u p.raise.alt p.forest c).then_do
    intro s g
    apply (tape_ok u q f.forest c).then_do
    intro r y
    exact thin_ok u d p f b g y E
  unfold I
  have := index_limit u c
  have := u.pos c
  omega


end
end FastLDMI.External
