import FastLDMI.Tier.Route.Grid

/-!
# Grid invariant in reverse order

The active groups need their own price constraints. Unrelated groups
can be at different stages of the descent.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Route
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {h i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}

open Material
variable {G : Sq K (m+n)} {Z : Grid (Fin m) (Fin n) K} {w₀ u₀ : Fin n}
  {Z₀ : Square K m k} {B : Matrix V V K}


structure Filtered (x : Traverse.State V K) (e : V ≃ Fin m) (G : Sq K (m+n)) : Prop where
  alt : Alt (Pending.decode G)
  valid : ∀ i j, x.m (e.symm i) = x.m (e.symm j) →
    Frontier.core (Pending.decode G) i j ≠ 0 → - x.q (e.symm i) ≤ x.q (e.symm j)

theorem seeded (n : ℕ) (e : V ≃ Fin m) (a : Alt B) (u : Respects (-y.q) y.q B) :
    Filtered y e (Stream.seed n e B).val := by
  constructor
  · rw [seed_decode]
    exact pad_alt _ (alt_neg (root_alt e a))
  intro i j _ h
  rw [seed_decode] at h
  exact u.neg (i:=e.symm i) (j:=e.symm j) h

namespace Step
variable (z : Step policy x s y)
include z

theorem high (v : Filtered y e G) :
    Sectional.Allowed (Trial.region e s) (y.q ∘ e.symm) (Frontier.core (Pending.decode G)) :=
  fun i j a b => v.valid i j (((z.scope _).mp a).trans ((z.scope _).mp b).symm)

theorem low (v : Filtered y e G) :
    Sectional.Allowed (Trial.region e s) (lower e s) (Frontier.core (Pending.decode G)) := by
  have t := z.high v
  rw [z.upper_eq] at t
  exact t.reduce (core_alt v.alt) z.positive.le

theorem slice (r : Axis V) (w u : Fin n) (v : Filtered y e G) :
    Filtered x e (applyList G (tick r e s w u)) := by
  obtain ⟨a,b⟩ := z.action_valid w u v.alt (z.low v)
  constructor
  · rw [Trial.tick_eq r e z.good]
    exact a
  intro i j t n
  by_cases h : Trial.region e s i
  · rw [Trial.tick_eq r e z.good] at n
    exact b h ((z.closed t).mp h) n
  have k : ¬Trial.region e s j := mt (z.closed t).mpr h
  have g : Trial.EqualOn (Trial.active (also (Trial.region e s)) ∅)
      (Pending.decode G) (Pending.decode G) := fun _ _ _ _ => rfl
  have q : Trial.Separate (also (Trial.region e s)) (Trial.region e s) := fun _ u => u
  have l := Trial.outside z.good (Trial.localize e z.good) q r g
    (notMem_empty w) (notMem_empty u)
  have p : Frontier.core (Pending.decode (applyList G (tick r e s w u))) i j =
      Frontier.core (Pending.decode G) i j := l (inl i) (inl j) h k
  rw [p] at n
  rw [(z.outside h).2.1,(z.outside k).2.1]
  exact v.valid _ _ (z.finer t) n

end Step

namespace Track
variable (z : Track policy F)

theorem extract (r : Axis V) (e : V ≃ Fin m) (a : Alt B)
    (u : Respects (-(z.stage k).q) (z.stage k).q B) (α : Fin k) :
    ∃ Z, Filtered (z.stage (α.val+1)) e Z ∧
      Trial.Ready e F (result r e F B) α Z := by
  obtain ⟨Z,v,_,p⟩ := Trial.extract_trial r e F a (fun i => (z.step i).good)
    z.ordered (fun i => Filtered (z.stage i) e) (seeded _ _ a u)
    (fun i _ h => (z.step i).slice r _ _ h) α
  exact ⟨Z,v,p⟩

end Track


end
end FastLDMI.Tier.Route
