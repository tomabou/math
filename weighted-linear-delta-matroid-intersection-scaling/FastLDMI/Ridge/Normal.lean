import FastLDMI.Ridge.Adjust
import FastLDMI.Tier.Clipped

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Ridge
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Crossing
variable {J : Finset (Fin k)} {c : Fin k → ℕ}

def Trimmed (n : ℕ) (X : Stripe V K) :=
  ∀ i, Tier.Clipped n .empty (group X i) (X.m i) (X.nodes (X.m i))

variable {X Y : Stripe V K} {B E : Matrix V V K}

theorem trimmed {F : V → Prop} {x : Store V K}
    (h : Tier.Normal n .empty F x) (t : ∀ i, F i) : Trimmed n (stripe x) := by
  intro i
  have a := h i (t i)
  rwa [show region F x.m (x.m i) = group (stripe x) i by ext; simp [region,t,group,stripe]] at a

theorem trim_step (e : Step P U X B o Y E) (a : Trimmed n Y) (d : Fintype.card V < n) :
    Trimmed n X ∧ ∀ j, o.row j ≠ 0 → o.low.q j ≤ o.low.q o.hub + 2*o.len := by
  cases e with
  | @branch x L h y f b M c e =>
    have w := a h
    unfold group at w
    rw [e.fixed,e.tag] at w
    cases w with
    | held _ t _ => cases t
    | fork _ r k =>
      refine ⟨fun i => ?_,fun j u => ?_⟩
      · by_cases q : Y.m i = h
        · rw [e.inside q]
          simpa only [opening,if_pos q,if_pos (e.sub q)] using k i q
        rw [e.outside q]
        simpa only [opening,if_neg q,e.valid.fixed] using a i
      have q : Y.m j = h := by
        by_contra t
        exact u (if_neg t)
      simp only [emit,if_pos q] at u ⊢
      have m : Tier.Inventory.size (fun j => Y.m j = h) < n :=
        lt_of_le_of_lt (card_le_univ _) d
      exact r m j q u

theorem short_of_trimmed (L : Unroll.Path P U s) (a : Trimmed n (L.x k))
    (d : Fintype.card V < n) : Short s := by
  have go (h : ℕ) (e : h ≤ k) : Trimmed n (L.x h) := by
    induction e using Nat.decreasingInduction with
    | self => exact a
    | of_succ i b ih => exact (trim_step (L.step ⟨i,b⟩) ih d).1
  exact fun i => (trim_step (L.step i) (go _ i.isLt) d).2

end
end FastLDMI.Ridge
