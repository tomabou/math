import FastLDMI.External.Unit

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

structure Enabled (C D : Finset V) (s r : List (Event V K)) (c : ℕ) : Prop where
  length : s.length ≤ C.card
  scope : r.length ≤ C.card
  legal : ListOK C r
  sum : Shade.Economy D (Shade.mask D s c) C.card c r
  side : Borderless (inside C) (Veil.forward (Shade.mask D s c) r)

structure Completed (C D : Finset V) (c : ℕ) (M : Matrix V V K) (A : Matrix V W K)
    (p : Packet V W K) : Prop where
  done : Fits C A M p
  wide : p.2.1.length ≤ C.card
  thin : p.2.1.length ≤ (40+10*c)*D.card^3

def take (v : Axis V) (w : Axis W) (C D : Finset V) (s r : List (Event V K))
    (k t : ℕ) (b : Bool) (A : Matrix V W K) :=
  drive v w C D s k t b r A

theorem take_ok (u : Rate v w G K C D n β) (j : Enabled C D s r c) (b : Bool)
    (A : Matrix V W K) :
    (take v w C D s r (3*(c*D.card)) (Armed.threshold C.card D.card) b A).Ensures
      (Completed C D c (transport b (Shade.mask D s c) r) A)
      (16000 * unit c β n C D) := by
  have h := Shear.main u.size j.length j.legal j.scope (k:=3*(c*D.card)) j.sum b A
  refine ⟨⟨h.1.1,serve_length _ _ u.size.few j.legal j.scope ..,h.1.2⟩,h.2.trans ?_⟩
  exact (le_of_eq (by ring :
    16000*(c+1)*n*C.card*D.card = 16000*((c+1)*n*C.card*D.card))).trans
      (Nat.mul_le_mul_left 16000 (u.beta c))

theorem Enabled.border (j : Enabled C D s r c) (b : Bool) :
    Borderless (inside C) (transport b (Shade.mask D s c) r) := by
  cases b
  · exact j.side
  exact j.side.inv

def flush (G : MM.Kernels) (v : Axis V) (w : Axis W) (C : Finset V)
    (d : ℕ) (p : Packet V W K) := do
  let A ← fst p
  let q ← snd p
  let l ← fst q
  let y ← display v w C A
  accumulate G.thin v w C d l y


end
end FastLDMI.External
