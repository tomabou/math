import FastLDMI.Scant.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Peel
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Ridge Crossing Scant
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}

/-- Time intervals are taken along each branch. -/
def Convex (s : Fin k → Event V K) (J : Finset (Fin k)) :=
  ∀ ⦃α γ ρ⦄, α ∈ J → ρ ∈ J → α ≤ γ → γ ≤ ρ →
    (s α).scope ⊆ (s γ).scope → (s γ).scope ⊆ (s ρ).scope → γ ∈ J

def Latest (J : Finset (Fin k)) (u : Fin k) :=
  u ∈ J ∧ ∀ a ∈ J, a ≤ u

def big (o t : Event V K) :=
  t.hub ∈ o.scope ∧ o.scope.card < 2*t.scope.card

instance (o t : Event V K) : Decidable (big o t) := by unfold big; infer_instance

def part (s : Fin k → Event V K) (J : Finset (Fin k)) (u : Fin k) :=
  J.filter fun a => big (s u) (s a)

@[simp] theorem mem_part : α ∈ part s J u ↔ α ∈ J ∧ big (s u) (s α) := mem_filter

theorem scope_nonempty (L : Unroll.Path P U s) (u : Fin k) :
    0 < (s u).scope.card := card_pos.mpr ⟨_,(L.step u).hub⟩

theorem center (L : Unroll.Path P U s) (t : Latest J u) : u ∈ part s J u :=
  mem_part.mpr ⟨t.1,(L.step u).hub,by have := scope_nonempty L u;omega⟩

theorem sub (L : Unroll.Path P U s) (t : Latest J u) (d : α ∈ part s J u) :
    (s α).scope ⊆ (s u).scope := by
  obtain ⟨e,y,_⟩ := mem_part.mp d
  exact L.laminar (t.2 _ e) (L.step α).hub y

theorem included (L : Unroll.Path P U s) (t : Latest J u) (a : α ∈ part s J u)
    (b : γ ∈ part s J u) (d : α ≤ γ) : (s α).scope ⊆ (s γ).scope := by
  have h : ((s α).scope ∩ (s γ).scope).Nonempty := by
    by_contra p
    have z := card_le_card (union_subset (sub L t a) (sub L t b))
    have v := card_union_add_card_inter (s α).scope (s γ).scope
    rw [not_nonempty_iff_eq_empty.mp p,card_empty] at v
    have e := (mem_part.mp a).2.2
    have f := (mem_part.mp b).2.2
    omega
  obtain ⟨i,n⟩ := h
  exact L.laminar d (mem_inter.mp n).1 (mem_inter.mp n).2

theorem grows (L : Unroll.Path P U s) (t : Latest J u) (a : α ∈ part s J u)
    (b : γ ∈ J) (h : (s α).scope ⊆ (s γ).scope) : γ ∈ part s J u := by
  have q := (L.step α).hub
  have i := sub L t a q
  have v := L.laminar (t.2 _ b) (h q) i
  exact mem_part.mpr ⟨b,v (L.step _).hub,(mem_part.mp a).2.2.trans_le
    (Nat.mul_le_mul_left _ (card_le_card h))⟩

theorem rest (L : Unroll.Path P U s) (t : Latest J u) (c : Convex s J) :
    Convex s (J \ part s J u) := by
  intro α γ ρ a b y z p q
  obtain ⟨b,n⟩ := mem_sdiff.mp b
  have e := c (mem_sdiff.mp a).1 b y z p q
  exact mem_sdiff.mpr ⟨e,fun h => n (grows L t h b q)⟩

end
end FastLDMI.Peel
