import FastLDMI.Global.Relabel.Record

/-! # Reindexing a complete local correctness certificate -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Relabel
open Finder Polar Bundle Arms
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {e : U ≃ V} {s : Slots V} {t : Slots U} {u : Record V K} {w : Record U K}
    {p : V} {i j k : U} {D E : Finset U} {d : Finset V}
    {B : Matrix V V K} {f x y : V → K} {X : Matrix U U K} {g z : U → K}
variable (a : Frame e t s) (c : ∀ i, i ∈ D ↔ e i ∈ d)

include a in
theorem correct (b : Same e w u) (r : u.Correct (e k) s B f) :
    w.Correct k t (B.submatrix e e) (f ∘ e) := by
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
  · intro D z y
    have v : (y ∘ e.symm) ∘ e = y := by ext;simp
    rw [← v]
    intro h
    obtain ⟨j,p,q⟩ := r.covers _ (a.symm.allowed (pullback (image e D)) z) _
      ((a.success (image e D)).mp h)
    obtain ⟨j,rfl⟩ := e.surjective j
    exact ⟨j,(b.indices _).mpr p,by rw [b.row,dot];exact q⟩
  · intro i z y
    have v : (y ∘ e.symm) ∘ e = y := by ext;simp
    rw [← v,b.higher,b.row,dot,a.success (b.pick i)]
    exact r.leading _ ((b.indices _).mp z) _
  intro i h D z v t y
  have y' : (y ∘ e.symm) ∘ e = y := by ext;simp
  rw [← y',b.higher,a.success (image e D)]
  exact r.strict _ ((b.indices _).mp h) _ (a.symm.allowed (pullback (image e D)) z)
    (a.beyond (b.pick i) (image e D) v) (b.inequality t) _

end
end FastLDMI.Global.Relabel
