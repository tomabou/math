import FastLDMI.Tier.Balance.Edit

/-! # Exposing all ordinary branches through a bounded depth -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q p : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


def policy (s : ℕ) : Policy := ⟨0,some s⟩

theorem policy_in (s : ℕ) : (policy s).within 0 := by
  rintro i h
  have e : (s:ℤ) = i := Option.some.inj h
  rw [← e];omega

theorem thinning (u : Inventory.Account m Y c a b) : Inventory.Account 0 Y c a b := by
  induction u with
  | free u => exact .free u
  | keep x y z _ _ ih => exact .keep x y z (Nat.zero_le _) ih
  | join d _ _ l r => exact .join d l r

theorem depth (u : Traverse.Valid (policy s) x a b) (i : V) : x.depth i ≤ s :=
  u.bounded i (Nat.zero_le _) _ rfl

def Safe (δ : ℤ) (x : Traverse.State V K) :=
  ∀ i, Guard x.bank (x.part (x.m i)) (x.m i) (x.nodes (x.m i)) (δ-x.depth i)

def Trim (m : ℕ) (x : Traverse.State V K) :=
  ∀ i, Clipped m x.bank (x.part (x.m i)) (x.m i) (x.nodes (x.m i))

def blank (x : Traverse.State V K) : Store V K := ⟨⟨x.m,x.q,0⟩,x.nodes⟩

theorem block_all (g : V → V) (h : V) :
    region All g h = (fun i => g i = h) := by ext i; simp [region,All]

theorem begin_safe (w : Clear Y All u δ) : Safe δ (beginFrom u Y) := by
  intro i
  have a := w i trivial
  rw [block_all] at a
  change Guard Y _ _ _ (δ-0)
  rw [sub_zero];exact a

theorem final_safe (z : Safe δ x) (r : Traverse.Valid (policy s) x a b) :
    Clear x.bank All (blank x) (δ-s) := by
  intro i _
  rw [block_all]
  exact (z i).mono (by have := depth r i;omega)

theorem begin_trim (w : Normal m Y All u) : Trim m (beginFrom u Y) := by
  intro i
  have a := w i trivial
  rw [block_all] at a
  exact a

theorem final_trim (z : Trim m x) : Normal m x.bank All (blank x) := by
  intro i _
  rw [block_all]
  exact z i

theorem allowed_depth (w : Opened (policy s) x a b h l z) : x.depth h + l ≤ s :=
  w.allowed (Nat.zero_le _) _ rfl

theorem plain (w : Opened (policy s) x a b h l z) (r : Safe δ x) (d : (s:ℤ) ≤ δ) :
    z.frame = none := by
  have t := r h
  rw [w.fixed] at t
  have a := allowed_depth w
  cases w.disk with
  | ordinary => rfl
  | packet tag mark =>
    rw [tag] at t
    have b := t.pinned mark
    omega
end
end FastLDMI.Tier.Expose
