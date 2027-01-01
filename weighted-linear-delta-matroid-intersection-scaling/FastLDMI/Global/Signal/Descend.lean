import FastLDMI.Global.Signal.Trace

/-! # Projection of one arbitrary marked response through a positive fork -/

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


open Table

theorem descend (t : Finder.Join g R h B k f l)
    (v : ∀ i, (w.item i).indices = univ)
    (o : w.Preparatory k (tight (join g R).q B) (exactRow (join g R).q k f))
    (free : k ∉ u.indices)
    (m : Hit (w.combine k u) k ((node g R B k f).rise k l) (allOf A) D j)
    (n : j ≠ k) :
    ∃ d : ∀ i, w.Label i,
      Tracks u w.slots (gram w.rows (tight (join g R).q B))
        (w.rows *ᵥ exactRow (join g R).q k f) (w.selected d) j ∧
      ∀ i, Hit (w.item i) (h i) (R i) (A i) (parts g D i) (d i).val := by
  obtain ⟨p,z,x,xp,mx,sx⟩ := m
  obtain ⟨p,y,a⟩ := ((t.decompose A).rule D x).mp ⟨p,z,xp⟩
  obtain ⟨d,ys,wit⟩ := nominate_all v p a ((t.decompose A).context x) y
  change x ⬝ᵥ extendRows k w.rows u j ≠ 0 at mx
  change ∀ i, i ≠ j → x ⬝ᵥ extendRows k w.rows u i = 0 at sx
  have xk := sx k n.symm
  rw [extendRows_row,if_pos rfl,Star.dot_unit] at xk
  rw [extendRows_row,if_neg n,lift_dot] at mx
  have nonempty : w.selected d ≠ ∅ := fun b => (w.rest o.alt o.unit b).mp ys xk
  refine ⟨d,⟨Shelf.allowed d,w.rows *ᵥ eraseHub k x,(o.check nonempty x).mp ys,mx,?_⟩,wit⟩
  intro i a b
  have w := sx i b
  rwa [extendRows_row,if_neg (show i ≠ k from fun g => free (g ▸ a)),lift_dot] at w

end
end FastLDMI.Global.Signal
