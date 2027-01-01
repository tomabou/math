import FastLDMI.Tier.Batch.Retain

/-!
# Contents of a nested directory

The two counters store the total widths including one header per
packet, and the sum of the squared component sizes. They are proof
indices. The traversal never computes either number.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Inventory
open Polar Arbor Batch
noncomputable section

variable {V K U : Type} [DecidableEq V] [Fintype V]
  {C D L R : V → Prop} {Y Z : Bin V K} {d : Disk V K}
  {i j h : V} {m a b p q : ℕ}


def size (C : V → Prop) : ℕ := by
  classical
  exact (univ.filter C).card

def width (C : V → Prop) (d : Disk V K) := size (fun i => C i ∧ i ∈ d.history)

def DisjointUnion (C L R : V → Prop) :=
  (∀ i, C i ↔ L i ∨ R i) ∧ ∀ i, L i → ¬R i

def Closed (C : V → Prop) (Y : Bin V K) (D : V → Prop) :=
  ∀ i j, C i → Y.owner i = some j → (D i ↔ D j)

inductive Account (m : ℕ) : Bin V K → (V → Prop) → ℕ → ℕ → Prop
  | free {Y C} (a : ∀ i, C i → Y.owner i = none) : Account m Y C 0 0
  | keep {Y C h d a b} (root : C h) (pin : Pinned Y C h) (r : Y.read h = some d)
      (large : m ≤ size C)
      (inside : Account m (Y.under h) C a b) :
      Account m Y C (a + 1 + width C d) (b + (size C)^2)
  | join {Y C L R a b p q} (split : DisjointUnion C L R)
      (left : Account m Y L a b) (right : Account m Y R p q) :
      Account m Y C (a+p) (b+q)

omit [DecidableEq V] in
theorem size_span [Fintype U] {e : U → V} (s : Span C e) : size C = Fintype.card U := by
  classical
  have a : univ.filter C = univ.image e := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact ⟨s.fill i,by rintro ⟨j,rfl⟩; exact s.mem j⟩
  unfold size
  rw [show @Finset.filter V C _ univ = univ.image e from a,card_image_of_injective _ s.inj,
    card_univ]

omit [DecidableEq V] in
theorem size_mono (s : ∀ i, C i → D i) : size C ≤ size D := by
  apply Finset.card_le_card
  intro i h
  simp only [mem_filter,mem_univ,true_and] at h ⊢
  exact s _ h

omit [DecidableEq V] [Fintype V] in
theorem DisjointUnion.left (s : DisjointUnion C L R) (i : V) (p : L i) : C i :=
  (s.1 i).mpr (.inl p)

omit [DecidableEq V] [Fintype V] in
theorem DisjointUnion.right (s : DisjointUnion C L R) (i : V) (p : R i) : C i :=
  (s.1 i).mpr (.inr p)

namespace Account
variable (u : Account m Y C a b)
include u

theorem locate (t : C i) (e : Y.owner i = some j) : C j := by
  induction u with
  | free x => rw [x _ t] at e; contradiction
  | keep root pin =>
    rw [pin _ t] at e
    exact Option.some.inj e ▸ root
  | join split _ _ l r =>
    rcases (split.1 _).mp t with p|p
    · exact split.left _ (l p e)
    exact split.right _ (r p e)

theorem small (z : size C < m) (i : V) (t : C i) : Y.owner i = none := by
  induction u with
  | free x => exact x i t
  | keep => omega
  | join s _ _ l r =>
    rcases (s.1 _).mp t with p|p
    · exact l (lt_of_le_of_lt (size_mono s.left) z) p
    exact r (lt_of_le_of_lt (size_mono s.right) z) p

theorem empty (g : ∀ i, C i → Y.owner i = none) : a = 0 ∧ b = 0 := by
  induction u with
  | free => exact ⟨rfl,rfl⟩
  | keep root pin =>
    have e := pin _ root
    rw [g _ root] at e
    contradiction
  | join s _ _ l r =>
    obtain ⟨u,v⟩ := l (fun i p => g i (s.left i p))
    obtain ⟨y,z⟩ := r (fun i p => g i (s.right i p))
    simp [u,v,y,z]

theorem same (e : SameBank C Y Z) : Account m Z C a b := by
  induction u with
  | free x => exact .free (e.free.mpr x)
  | keep root pin r large inner =>
    apply Account.keep root (e.pinned.mpr pin) ((e.read root).trans r) large
    rw [e.under root]
    exact inner
  | join s _ _ l r => exact .join s (l (e.sub s.left)) (r (e.sub s.right))

end Account
end
end FastLDMI.Tier.Inventory
