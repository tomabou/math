import FastLDMI.Global.Signal.Choice

/-! # Following an actual marked coordinate down one cached fork -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Signal
open Polar Bundle Arms Arbor Finder Badge
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)} {o : W ≃ U} {s : Slots U}
    {D : Finset V} {J : Finset U} {E : Finset W}


theorem divide {i' : U} (f : Stamp X Y e k u) (d : Ready P C x L X)
    (a : Branch P C h q M l φ x L)
    (t : Span C e) (z : e k = h) (fr : Frame X x e s)
    (v : u.Correct k s (X.contact x e) (X.probe x e k φ))
    (p : Alt P.mat) (n : Honest P)
    (r : ∀ i, e (heads i).val = i.val)
    (b : Hit (Y.read e) k (P.tile e q M) (· ⊆ univ) (localize e D) i')
    (m : i' ≠ k) :
    ∃ J, Tracks u s (X.contact x e) (X.probe x e k φ) J i' ∧ Traced P C x L X D e J := by
  let y := d.family a.low t r
  have e₀ : y.slots = s := by
    have g := d.frame a.low t r
    have a' : y.slots.hub = s.hub := funext fun j => t.inj ((g.hub j).trans (fr.hub j).symm)
    have b' : y.slots.usable = s.usable := g.usable.trans fr.usable.symm
    have c' : y.slots.height = s.height := g.height.trans fr.height.symm
    exact (show ∀ a b : Slots U, a.hub = b.hub → a.usable = b.usable →
      a.height = b.height → a = b by rintro ⟨_,_,_⟩ ⟨_,_,_⟩;simp;tauto) _ _ a' b' c'
  subst s
  rw [f.record d a.low t r v.legal,← formation a t z,← all_cut (NamesAt x e)] at b
  have o := prepare a t z r (shelf := y) p n (d.sound a.low t r)
  obtain ⟨s₀,t₀,m₀⟩ := descend (meeting a t z r p) (w := y) (fun _ => rfl) o v.spare b m
  refine ⟨y.selected s₀,?_,traced d a.low t r p n s₀ m₀⟩
  rw [d.rows a.low t r] at t₀
  exact t₀

end
end FastLDMI.Global.Signal
