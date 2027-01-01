import FastLDMI.External.Core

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

def thin (G : MM.Kernels) (v : Axis V) (w : Axis W) (C D : Finset V) (s r : List (Event V K))
    (k t d : ℕ) (m : V → V) (M : Matrix V V K) (E : Matrix W V K) := do
  let L ← core v w C D s r k t M
  let F ← action G v w C D s s k t d false E
  let H ← pair v w C m F L
  action G v w C D s r k t d true H

theorem thin_ok (u : Rate v w G K C D n β) (d : D.card^4 ≤ C.card)
    (p : Given t c P Q C D h x L) (f : Solved t P Q C h x.q L (x.nodes h) z M)
    (b : History t (c*D.card) P Q D C h x.q L (x.nodes h) z M)
    (g : Shade.Run P C x L s) (y : Shade.Run Q C z.out M r) (E : Matrix W V K) :
    (thin G v w C D s r (3*(c*D.card)) (Armed.threshold C.card D.card)
      C.card.sqrt P.mate z.rotation E).Ensures (Acts C E z.rotation)
      (250000*unit c β n C D) := by
  have j := Shade.economical p f b g y ((Nat.pow_le_pow_right (card_pos.mpr p.nonempty)
    (by decide : 2 ≤ 4)).trans d)
  have a : Enabled C D s s c := ⟨g.1,g.1,Shear.valid g,j.1,Veil.sides p.forest g _⟩
  have a' : Enabled C D s r c := ⟨g.1,y.1,Shear.valid y,j.2,Veil.sides f.forest y _⟩
  have m := Veil.paired p f b g y
  let U := unit c β n C D
  unfold thin
  apply Ensures.mono (n:=36000*U+1+(105000*U+1+(1500*U+1+105000*U)))
  · apply (core_ok u a a' z.rotation).then_do
    intro R b₀
    apply (action_ok u d a false E).then_do
    intro F f₀
    apply (pair_ok u (fun i e => p.forest.mate e) p.ordinary b₀ m c F).then_do
    intro H h₀
    apply (action_ok u d a' true H).post
    intro Y y₀
    rw [← Veil.compose g y (Shade.mask D s c) z.rotation]
    exact Acts.comp (Acts.comp f₀ h₀ (.inl a.side)) y₀ (.inr a'.side.inv)
  unfold U;have := u.pos c;omega


end
end FastLDMI.External
