import FastLDMI.Global.Finder.Shear
import FastLDMI.Rebuild.Transfer
import FastLDMI.Rebuild.Down

/-! # An untouched subtree has no new leading contacts at the incoming port -/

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


namespace Quiet
variable {A : Matrix V V K} {S' : Table V K} {Q : Rep V K} {q : V → ℤ}
    {z : V → K} {d : Finset V} {u : Arms.Point k K}

structure Update (S S' : Table V K) (A : Matrix V V K) : Prop where
  alt : Alt A
  eq : S'.q = S.q
  filtered : Respects (-S.q) S.q A
  rel : Table.Relation S' S ∅ (slide A)

namespace Update
variable (up : Update S S' A)
include up

theorem convey (p : proposal k S W d u) :
    ∃ v, proposal k S' W d v ∧ v.vec = fun i =>
      if i = k then tight S.q A k ⬝ᵥ u.vec + u.vec k else u.vec i := by
  have alt := tight_alt up.alt S.q
  have g := slide_preserves up.alt up.filtered
  have e := up.rel.exact (by rw [up.eq]; exact g) p.2.1 p.2.2
  have l := (up.rel.inputs d).mpr p.2.1
  simp only [up.eq,lead_slide,show d ∆ ∅ = d from by ext; simp [mem_symmDiff]] at e l
  exact ⟨⟨_,_,e.plane,(flatAction _ alt).ray (slide_iso alt) u.valid u.ray⟩,⟨p.1,l,e⟩,coord _ alt _⟩

theorem blank (h : Firm k S) (b : Firm k S') :
    tight S.q A k = 0 := by
  by_contra n
  obtain ⟨d,v,g,t⟩ := h.pick (fun _ => True.intro) n
  by_cases y : d = ∅
  · subst d
    exact (h.empty_read g).mp t ((tight_alt up.alt S.q).diag k)
  obtain ⟨w,p,e⟩ := up.convey g
  have z := b.hub p y
  simp only [e,↓reduceIte,h.hub g y,add_zero] at z
  exact t z
end Update

end Quiet

end
end FastLDMI.Global.Finder
