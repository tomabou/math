import FastLDMI.External.Panel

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

def core (v : Axis V) (w : Axis W) (C D : Finset V)
    (s r : List (Event V K)) (k t : ℕ) (M : Matrix V V K) := do
  let L ← panel v w C D s s k t true
  let N ← panel v w C D s r k t false
  sandwich v C L M N

theorem core_ok (u : Rate v w G K C D n β)
    (a : Enabled C D s s c) (b : Enabled C D s r c) (M : Matrix V V K) :
    (core v w C D s r (3*(c*D.card)) (Armed.threshold C.card D.card) M).Ensures
      (Maps C (Veil.middle (Shade.mask D s c) s r M))
      (36000*unit c β n C D) := by
  unfold core
  apply Ensures.mono (n:=16100*unit c β n C D+1+
    (16100*unit c β n C D+1+3200*unit c β n C D))
  · apply (panel_ok u a true).then_do
    intro L h
    apply (panel_ok u b false).then_do
    intro N g
    refine ⟨?_,sandwich_le u c L M N⟩
    intro U _ _ e y
    rw [sandwich,bind_val,times_val _ _ _ _ y,times_val _ _ _ _ y,h y,g y,Veil.middle,
      b.side.right y,a.side.inv.left y]
    rfl
  have := u.pos c; omega

def joinAt (m : V → V) (E : Matrix W V K) (M : Matrix V V K) (i : W) (j : V) := do
  let k ← read m j
  let a ← cell E i j
  let b ← cell M j j
  let c ← cell E i k
  let d ← cell M k j
  let x ← fmul a b
  let y ← fmul c d
  fadd x y

def pair (v : Axis V) (w : Axis W) (C : Finset V)
    (m : V → V) (E : Matrix W V K) (M : Matrix V V K) :=
  slab w v univ C (joinAt m E M)

theorem pair_ok (u : Rate v w G K C D n β) (p : ∀ i ∈ C, m i ∈ C)
    (q : ∀ i ∈ C, m i ≠ i) (g : Maps C L M) (a : Veil.Paired C m L)
    (c : ℕ) (E : Matrix W V K) :
    (pair v w C m E M).Ensures (Acts C E L) (1500 * unit c β n C D) := by
  constructor
  · apply acts
    intro i j k
    rw [pair,slab_val,if_pos ⟨mem_univ _,k⟩,Veil.pair_costed_entry a p q E i k]
    simp only [joinAt,bind_val,Pulse.read,cell_val,fmul,fadd,g.congr k k,g.congr (p _ k) k]
  apply le_trans _ (Nat.mul_le_mul_left 1500 (u.data c))
  rw [← mul_assoc]
  apply slab_budget _ _ _ _ _ _ u.size.positive u.size.nontrivial
  · intros; simp [joinAt,bind_time,Pulse.read,fmul,fadd]
  · have := u.size.ground;have := u.size.rows;omega
  rw [card_univ,← w.length_eq]
  exact Nat.mul_le_mul_right _ u.size.rows


end
end FastLDMI.External
