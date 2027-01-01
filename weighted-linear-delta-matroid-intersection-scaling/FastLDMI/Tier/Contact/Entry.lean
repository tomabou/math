import FastLDMI.Tier.Forced.Plan

/-! # Pre-contact and post-contact congruences on physical slots -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Contact
open Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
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
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}


abbrev Record (K : Type) (m : ℕ) := Matrix (Fin m) (Fin m) (Option K)
abbrev State (K : Type) (m : ℕ) := Sq K m × Record K m

def band (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) :=
  Trial.region e (F α)

instance (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) :
    DecidablePred (band e F α) := fun _ => by unfold band Trial.region; infer_instance

def prior (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) (A : Sq K m) :=
  let L := Stream.linear e (F α)
  Lᵀ * A * L + Stream.contact e (F α)

def inverse (o : Adapt.Output K k m) (α : Fin k) :=
  fork (o.hub α) (-(o.rho α))

def post (o : Adapt.Output K k m) (α : Fin k) (A : Sq K m) :=
  (inverse o α)ᵀ * A * inverse o α

def core (G : Square K m k) := -Frontier.core (Pending.decode G)

theorem at_core (X : Grid (Fin m) (Fin n) K) (P Q : Sq K m) :
    Frontier.core ((act (Fin n) P)ᵀ * X * act (Fin n) P + Frontier.pad (Fin n) Q) =
      Pᵀ * Frontier.core X * P + Q := by
  ext i j
  simp [Frontier.core,act,Frontier.pad,Matrix.mul_apply,Fintype.sum_sum_type]

theorem core_step (g : Regular t F) (r : Axis V) (e : V ≃ Fin m) (v : tiny t F α)
    (G : Square K m k) :
    core (Pass.edit r e F α G) = prior e F α (core G) := by
  have u : Frontier.core (Pending.decode G + tie K (e (F α).item.hub) (right α)) =
      Frontier.core (Pending.decode G) := by ext; simp [Frontier.core,tie_core]
  rw [core,Pass.decoding (g.good _),Pass.op,Trial.action,at_core,Trial.head,g.plain _ v,u,
    prior,core,Matrix.mul_neg,Matrix.neg_mul,neg_add,neg_neg]

def sweep (t : Policy) (e : V ≃ Fin m) (D : Finset (Fin m)) (F : Jobs V K k) :=
  Pass.keep (idle t e D F) (prior e F)

theorem before (g : Regular t F) (r : Axis V) (e : V ≃ Fin m)
    (D : Finset (Fin m)) (h : n ≤ k) (G : Square K m k) :
    core (Pass.down (edited t r e D F) n h G) = Pass.down (sweep t e D F) n h (core G) := by
  induction n generalizing G with
  | zero => rfl
  | succ n ih =>
    rw [Pass.down,Pass.down,Function.comp_apply,Function.comp_apply,ih]
    by_cases u : idle t e D F ⟨n,h⟩
    · rw [edited,sweep,keep_true u,keep_true u,core_step g r e u.1]
    rw [edited,sweep,keep_false u,keep_false u]
    rfl

end
end FastLDMI.Tier.Contact
