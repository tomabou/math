import FastLDMI.Global.Finder.Complete

/-! # Saturation passed to the local ordered kernel at a full merge -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}

namespace Shelf
variable {s : Shelf h K} {i : G} {x y : V} {d e : Finset V}
    {p q : ∀ i, s.Label i}


open Table

theorem full (m : s.flags.Exact (tests h K) (offer h R a))
    (c : ∀ i, Firm (h i) (R i)) (w : ∀ i d, a i d) :
    s.slots.usable = univ := by
  apply eq_univ_of_forall
  intro i
  let v : Part g (g i) := ⟨i,rfl⟩
  apply (s.usable v).mpr
  rw [(s.valid (g i)).complete (m (g i)) (c _) (w _)]
  exact mem_univ _

theorem detects (t : Join g R h B k f l)
    (y : Firm k ((node g R B k f).rise k l))
    (m : s.flags.Exact (tests h K) (offer h R a))
    (w : ∀ i d, a i d) (n : r ≠ 0) :
    ∃ p, armsTest h k (effective g R B k f) r (s.flags.virtual p) := by
  obtain ⟨d,u,e,q⟩ := y.pick (W := allOf a) (fun _ i => w _ _) n
  exact m.lift ((t.decompose a).context r) (((t.decompose a).rule d r).mp ⟨u,e,q⟩)

theorem total_at (b : s.Preparatory k B f) (a : s.slots.usable = univ)
    (n : ∀ r : V → K, r ≠ 0 → ∃ p, armsTest h k (fuse k f B) r (s.flags.virtual p)) :
    s.slots.Total (gram s.rows B) (s.rows *ᵥ f) := by
  have surj : Function.Surjective s.rows.mulVec := by
    intro y
    obtain ⟨r,m⟩ := s.free y
    exact ⟨r,funext fun i => m i (by rw [a]; exact mem_univ _)⟩
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp surj)
  refine ⟨b.pure,a,?_,?_⟩
  · intro q
    have e := b.unit
    rw [inj (q.trans (mulVec_zero _).symm)] at e
    exact zero_ne_one e
  intro r e
  obtain ⟨u,rfl⟩ := surj r
  refine ⟨u k,?_⟩
  have z : u - u k • f = 0 := by
    by_contra z
    obtain ⟨p,q⟩ := n _ z
    have t : (u-u k • f) k = 0 := by simp [b.unit]
    have l : s.selected p ≠ ∅ := fun y => ((s.rest b.alt b.unit y).mp q) t
    have h := Slots.shift ((b.check l _).mp q) (u k)
    have v : eraseHub k (u-u k • f) = u-u k • f := by rw [eraseHub,← t,Function.update_eq_self]
    rw [v,mulVec_sub,mulVec_smul,sub_add_cancel] at h
    exact e _ (allowed p) h
  rw [← mulVec_smul]
  exact congrArg s.rows.mulVec (sub_eq_zero.mp z)

theorem total (t : Join g R h B k f l)
    (y : Firm k ((node g R B k f).rise k l))
    (m : s.flags.Exact (tests h K) (offer h R a))
    (off : ∀ i j, g i = g j → B i j = 0)
    (c : ∀ i, Firm (h i) (R i)) (w : ∀ i d, a i d) :
    s.slots.Total (gram s.rows (tight (join g R).q B)) (s.rows *ᵥ exactRow (join g R).q k f) :=
  total_at (prepare t y m off) (full m c w) (fun _ n => detects t y m w n)

end Shelf

end
end FastLDMI.Global.Finder
