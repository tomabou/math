import FastLDMI.Tier.Visible.Prepare

/-! # How an ordinary fan transforms a probe column -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Forced
open Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}


def column (α : Fin k) (G : Square K m k) (i : Fin m) :=
  Pending.decode G (inl i) (inr (right α))

theorem column_change (E : Grid (Fin m) (Fin n) K) (M N : Sq K m) (u : Fin n) :
    (fun i => ((act (Fin n) M)ᵀ * E * act (Fin n) M + Frontier.pad (Fin n) N)
      (inl i) (inr u)) = Mᵀ *ᵥ (fun i => E (inl i) (inr u)) := by
  ext i
  simp [Matrix.mul_apply,Fintype.sum_sum_type,act,Frontier.pad,one_apply,mulVec,dotProduct,
    mul_comm]

theorem lower_column (g : Regular t F) (r : Axis V) (e : V ≃ Fin m) (G : Square K m k)
    (d : tiny t F β) (u : β ≠ α) :
    column α (Pass.edit r e F β G) = (Stream.linear e (F β))ᵀ *ᵥ column α G := by
  unfold column
  rw [Pass.decoding (g.good _),Pass.op,Trial.action,column_change,Trial.head,g.plain _ d]
  have x : right β ≠ right α := fun t => u (right_inj t)
  simp [tie,spoke,vecMulVec_apply,Star.delta,x]

theorem issue_column (g : Regular t F) (r : Axis V) (e : V ≃ Fin m)
    (d : tiny t F α) (a : Alt G) (u : virgin α G) :
    column α (Pass.edit r e F α G) = Stream.base e (F α) := by
  unfold column
  rw [Pass.decoding (g.good _),Pass.op,Trial.action,column_change,Trial.head,g.plain _ d]
  have x (i : Fin m) : Pending.decode G (inl i) (inr (right α)) = 0 := by
    rw [(Pending.decode_alt a).skew,u _,neg_zero]
  have y : (fun i => (Pending.decode G + tie K (e (F α).item.hub) (right α))
      (inl i) (inr (right α))) = Star.unitVec K (e (F α).origin) := by
    ext i
    simp [x,tie,spoke,vecMulVec_apply,Star.delta,g.origin _ d]
  rw [y,Stream.linear,Adapt.Stage.fan_eq,fork_back]
  simp

theorem column_unshift (G : Square K m k) (M : Sq K m) (α : Fin k) :
    column α (Trial.overlay G M) = column α G := by
  ext i
  simp [column,Trial.overlay_decode,Frontier.pad]

end
end FastLDMI.Tier.Forced
