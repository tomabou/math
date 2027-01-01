import FastLDMI.Global.Finder.Root

/-! # Certificates of maximality and exhaustion transported to physical variables -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {T I G V K : Type} [Fintype T] [Fintype I] [Fintype G] [Fintype V]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [DecidableEq V] [Field K]
    {F : Chart T I K} {x : Bed (Axes T I) K} {L : Matrix (Axes T I) (Axes T I) K}
    {a : Surface (plant F) All x L} {s : Shelf a.ports K}
    {D d : Finset (Axes T I)} {w : Finset I} {t : Finset T} {goal b n : ℕ}

def permitted (D : Finset (Axes T I)) (e : Finset I) :=
  axes (∅ : Finset T) e ⊆ D

theorem allowed_iff :
    a.layout.allowed (cutMask (name x.m) D) w ↔ permitted D w :=
  Arms.parts_subset

theorem Root.answer (r : Root s D)
    (m : Query.Selected (wire s) F.live goal t d b)
    (cheap : ∀ t w, F.tight t w → w.card ≤ n → permitted D w) :
    Query.Output F (permitted D) goal n t (resolved s d) b := by
  obtain ⟨j,z,h⟩ := r.layered.read m.mem m.reg m.max
  rw [recover z]
  obtain ⟨_,p,o⟩ := h.read r.layered.model r.represent
  refine ⟨o,allowed_iff.mp p,?_,m.gain,m.cap,?_⟩
  · intro w t u
    exact h.maximal_allowed r.layered.model r.represent t (allowed_iff.mpr u)
  intro small w q
  exact h.exhausted r.layered.model r.represent
    (fun t e b h => allowed_iff.mpr (cheap t e b h)) (r.layered.exhausted m.reg z (m.more small)) q

theorem Root.complete (r : Root s univ)
    (m : Query.Selected (wire s) F.live goal t d b) :
    F.tight t (resolved s d) ∧ F.saturated t (resolved s d) ∧ t.card = 2*b ∧
    b ≤ goal ∧ (b < goal → F.exhaustedAt t (resolved s d) n) := by
  have w := r.answer (n := n) m (fun _ _ _ _ => subset_univ _)
  exact ⟨w.tight,⟨w.tight,fun _ t => w.maximal _ t (subset_univ _)⟩,w.gain,w.cap,
    fun h => w.exhausted h _ Subset.rfl⟩

theorem Root.stop (r : Root s univ) (pos : 0 < goal)
    (m : Query.Selected (wire s) F.live goal t d 0) :
    d = ∅ ∧ F.stopped := by
  have z : t = ∅ := card_eq_zero.mp (by rw [m.gain,Nat.mul_zero])
  subst t
  refine ⟨r.neutral m.reg,?_⟩
  intro w j h n
  obtain ⟨v,a,f,b,g,e⟩ := (r.complete (n := Fintype.card I) m).2.2.2.2 pos
  have z := subset_empty.mp a
  subst v
  have y := r.strict _ g
  subst f
  have q := e w j h (card_le_univ _) (empty_subset _) (empty_subset _)
  rw [q,card_empty] at n
  contradiction

end
end FastLDMI.Global.Finder
