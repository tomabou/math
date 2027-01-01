import FastLDMI.Global.Finder.Span

/-! # Full-panel branch supplies the saturated one-source premise -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
variable {P : Input V K} {L M A : Matrix V V K}
    {k : U} {h : V} {q : V → ℤ} {e : U → V} {c : V → Prop}
    {φ : V → K} {l : ℤ} {x : Bed V K}
    {z : Twig V K} {u : Record U K} {a : U → Prop} {D : Finset U}


theorem full_source
    (b : Surface P c x M) (s : Span c e)
    {heads : Heads (NamesAt x e)} (r : ∀ i, e (heads i).val = i.val)
    {shelf : Shelf heads K} (t : Alt P.mat) (v : Honest P)
    (d : ∀ i, (shelf.valid i).exact (Outputs P x M e i) (cutMask (NamesAt x e) univ i)) :
    shelf.slots.usable = univ :=
  Shelf.full (s := shelf) (R := Outputs P x M e) (a := cutMask (NamesAt x e) univ) d
    (fun i => embedded t v (b.named s i) (b.child s i) (r i))
    (fun i d j _ => (mem_cut _).mpr (mem_univ _))


theorem complete_source
    (b : Branch P c h q L l φ x M) (s : Span c e) (m : e k = h)
    {heads : Heads (NamesAt x e)} (r : ∀ i, e (heads i).val = i.val)
    {shelf : Shelf heads K} (t : Alt P.mat) (v : Honest P)
    (d : ∀ i, (shelf.valid i).exact (Outputs P x M e i) (cutMask (NamesAt x e) univ i)) :
    shelf.slots.Total (gram shelf.rows (cutB e x)) (shelf.rows *ᵥ cutF e x k φ) := by
  have f := embedded t v b.face s m
  rw [← formation b s m] at f
  have z := Shelf.total (s := shelf) (meeting b s m r t) f
    (a := cutMask (NamesAt x e) univ) d (no_inside b s)
    (fun i => embedded t v (b.low.named s i) (b.low.child s i) (r i))
    (fun i d j _ => (mem_cut _).mpr (mem_univ _))
  have y : (Table.join (NamesAt x e) (Outputs P x M e)).q = x.q ∘ e := rfl
  rw [y] at z
  exact z

end
end FastLDMI.Global.Finder
