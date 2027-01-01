import FastLDMI.Tier.Route.Track

/-! # Partitions coarsen and every stored contact has a unique read time -/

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

variable {z : Track policy F}

namespace Track
variable (z : Track policy F)

def group (e : V ≃ Fin m) (t : ℕ) : Fin m → V := (z.stage t).m ∘ e.symm
def prices (e : V ≃ Fin m) (t : ℕ) : Fin m → ℤ := (z.stage t).q ∘ e.symm
def contains (e : V ≃ Fin m) (t : ℕ) (h : V) (f : Fin m) := z.group e t f = h

theorem scope (e : V ≃ Fin m) (α : Fin k) (f : Fin m) :
    Trial.region e (F α) f ↔ z.contains e (α.val+1) (F α).item.hub f :=
  (z.step α).scope _

theorem coarser (w : z.group e t f = z.group e t g) (d : t ≤ u) (h : u ≤ k) :
    z.group e u f = z.group e u g := by
  induction u,d using Nat.le_induction with
  | base => exact w
  | succ n _ ih => exact (z.step ⟨n,h⟩).finer (ih (by omega))

theorem together (b : Trial.region e (F α) f) (c : Trial.region e (F α) g) :
    z.group e (α.val+1) f = z.group e (α.val+1) g :=
  ((z.scope ..).mp b).trans ((z.scope ..).mp c).symm

theorem closed (b : z.group e t f = z.group e t g) (d : t ≤ α.val) :
    Trial.region e (F α) f ↔ Trial.region e (F α) g :=
  (z.step α).closed (z.coarser b d α.isLt.le)

theorem fixed (t : ℕ) (i : V) : (z.stage t).m ((z.stage t).m i) = (z.stage t).m i := by
  obtain ⟨_,_,u⟩ := z.valid t
  exact u.fixed i

include z in
theorem ordered : Trial.Ordered F := by
  intro α β h i l a b
  have m := ((z.step α).scope i).mp a
  have n := ((z.step α).scope l).mp b
  have e : (z.stage (α.val+1)).m i = (z.stage (α.val+1)).m l := m.trans n.symm
  have g : ∀ u, α.val+1 ≤ u → u ≤ k → (z.stage u).m i = (z.stage u).m l := by
    intro u d a
    induction u,d using Nat.le_induction with
    | base => exact e
    | succ t _ ih => exact (z.step ⟨_,a⟩).finer (ih (by omega))
  exact (z.step β).closed (g β h β.isLt.le)

theorem starts (c : t ≤ k) (u : z.group e t f ≠ z.group e t g)
    (w : ∀ α : Fin k, α.val = t → Trial.region e (F α) f ∧ Trial.region e (F α) g) :
    Sweep.Starts (Reform.zones e F) f g t := by
  refine ⟨c,fun α => ?_⟩
  simp only [Reform.zone_at]
  constructor
  · exact fun d h => u (z.coarser (z.together (α:=α) h.1 h.2) d c)
  intro d
  let β : Fin k := ⟨t,lt_of_le_of_lt d α.isLt⟩
  obtain ⟨a,b⟩ := w β rfl
  rcases d.eq_or_lt with v|v
  · have r : β = α := Fin.ext v
    rw [r] at a b
    exact iff_of_true a b
  exact z.closed (z.together a b) v

theorem first (x : Reform.Correct e F q D R v.matrix v) (b : Alt v.matrix)
    (y : Trial.Answers e F X D R)
    (a : Trial.region e (F α) f) (w : Trial.region e (F α) g)
    (u : z.group e α f ≠ z.group e α g) :
    v.log.contacts f g = Reform.contactAt v α f g := by
  apply x.get b z.ordered y
  apply z.starts α.isLt.le u
  exact fun β h => (Fin.ext h : β = α).symm ▸ And.intro a w

theorem last (x : Reform.Correct e F q D R v.matrix v) (b : Alt v.matrix)
    (y : Trial.Answers e F X D R)
    (u : z.group e k f ≠ z.group e k g) :
    v.log.contacts f g = Reform.contactAt v k f g :=
  x.get b z.ordered y (z.starts le_rfl u fun α h => (α.isLt.ne h).elim)

end Track

end
end FastLDMI.Tier.Route
