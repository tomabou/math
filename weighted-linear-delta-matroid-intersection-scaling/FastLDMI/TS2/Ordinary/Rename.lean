import FastLDMI.TS2.Direct.Propagate

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Ordinary

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}

open Relabel
variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {e : U ≃ V} {s : Slots V} {t : Slots U} {u : Record V K} {w : Record U K}
    {p : V} {i j k : U} {D E : Finset U} {d : Finset V}
    {B : Matrix V V K} {f x y : V → K} {X : Matrix U U K} {g z : U → K}
variable (a : Relabel.Frame e t s) (c : ∀ i, i ∈ D ↔ e i ∈ d)

include a in
theorem correct (b : Relabel.Same e w u) (r : Direct.Solution u (e k) s B f) :
    Direct.Solution w k t (B.submatrix e e) (f ∘ e) := by
  constructor
  · exact mt (b.indices _).mp r.spare
  · intro i p;rw [b.height];exact r.pos _ ((b.indices _).mp p)
  · intro i p n y h
    rw [b.height] at h
    obtain ⟨j,c,z⟩ := r.packed _ ((b.indices _).mp p) n y h
    obtain ⟨j,rfl⟩ := e.surjective j
    exact ⟨j,(b.indices _).mpr c,by rw [b.height]; exact z⟩
  · exact b.free r.free
  · intro i p j z
    rw [b.vector]
    exact r.supp _ ((b.indices _).mp p) _ (mt (a.usable j).mpr z)
  · intro i p
    rw [b.row,dot]
    exact r.orth _ ((b.indices _).mp p)
  · intro i p
    exact a.allowed (b.pick i) (r.legal _ ((b.indices _).mp p))
  · intro i p h
    apply r.used _ ((b.indices _).mp p)
    rw [← equal (b.pick i),h,image_empty]

  intro i z y
  have v : (y ∘ e.symm) ∘ e = y := by ext;simp
  rw [← v,b.row,dot,a.success (b.pick i)]
  exact r.exact _ ((b.indices _).mp z) _

end Ordinary

end
end FastLDMI.TS2
