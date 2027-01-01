import FastLDMI.Global.Signal.Nominate

/-! # A selected virtual child precisely when the real support meets it -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Signal
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V G K : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [Field K]
    {k i j : V} {s : Slots V} {B : Matrix V V K} {f x y : V → K}
    {u : Record V K} {m : Heavy.Machine V K} {D : Finset V} {q : V → ℤ} {a : ℤ}
    {g : V → G} {h : Heads g} {R : Table.Tables g K} {w : Shelf h K}
    {T : Table V K} {W : Finset V → Prop} {A : Arms.Allowed g} {l : ℤ}
    {p : Arms.Point k K}


theorem Hit.empty (t : Board k u) (d : t.exact T W) (f : Firm k T)
    (v : Hit u k T W D i) : i = k ↔ D = ∅ := by
  obtain ⟨p,o,y,r,n,z⟩ := v
  constructor
  · rintro rfl
    by_contra b
    have m : t.flag.support t.blank ⊂ D := by rw [t.blank_eq];exact empty_ssubset.mpr (nonempty_iff_ne_empty.mpr b)
    obtain ⟨j,a,e⟩ := d.strict _ _ _ m o _ r
    exact e (z _ fun q => (t.flag.improves_irrefl _ ((show j = t.blank from Subtype.ext q) ▸ a)))
  rintro rfl
  by_contra bad
  exact (f.empty_read o).mp r (by have w := z k (Ne.symm bad); rwa [t.unit,Star.dot_unit] at w)

theorem Hit.exists (t : Board k u) (full : u.indices = univ) (d : proposal k T W D p) :
    ∃ i, Hit u k T W D i := by
  have b : ∃ j, p.vec j ≠ 0 := by
    by_contra! q
    exact p.ray.ne (funext q)
  obtain ⟨j,q⟩ := b
  obtain ⟨i,e,_⟩ := nominate t full (show p.reads (Star.unitVec K j) by
    change Star.unitVec K j ⬝ᵥ p.vec ≠ 0; rw [Star.unit_dot]; exact q)
  exact ⟨i,p,d,e⟩

theorem nominate_all (v : ∀ i, (w.item i).indices = univ)
    (p : ∀ i, Ports h K i) (a : ∀ i, offer h R A i (parts g D i) (p i))
    {run : (∀ i, Ports h K i) → Prop} (c : Context (tests h K) run) (m : run p) :
    ∃ d : ∀ i, w.Label i, run (w.flags.virtual d) ∧
      ∀ i, Hit (w.item i) (h i) (R i) (A i) (parts g D i) (d i).val := by
  refine c.convert m (fun i j => (w.flags i).arm j)
    (fun i j => Hit (w.item i) (h i) (R i) (A i) (parts g D i) j.val) ?_
  intro i r t
  obtain ⟨j,e,n⟩ := nominate (w.valid i) (v i) t
  exact ⟨⟨j,by rw [v];exact mem_univ _⟩,⟨p i,a i,e⟩,n⟩

end
end FastLDMI.Global.Signal
