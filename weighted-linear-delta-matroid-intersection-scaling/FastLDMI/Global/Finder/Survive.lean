import FastLDMI.Global.Finder.Absent

/-! # Persistence of flag certificates on an unmarked positive branch -/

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

namespace Update
variable (up : Update S S' A)
include up

theorem inv : Update S' S (-A) := by
  constructor
  · exact Star.alt_of_quad fun z => by rw [neg_mulVec,dotProduct_neg,Star.alternating up.alt,neg_zero]
  · exact up.eq.symm
  · rw [up.eq]
    intro i j n
    exact up.filtered (by simpa using n)
  simpa only [slide_inv] using up.rel.inv (slide_iso up.alt)

theorem carry (h : Firm k S) (b : Firm k S') (p : proposal k S W d u) :
    ∃ v, proposal k S' W d v ∧ ∀ r, u.reads r ↔ v.reads r := by
  obtain ⟨v,g,e⟩ := up.convey p
  have y : v.vec = u.vec := by
    ext i
    by_cases c : i = k <;> simp [e,c,up.blank h b]
  exact ⟨v,g,fun r => by rw [Arms.Point.reads,Arms.Point.reads,y]⟩

theorem board {a : Record V K} (h : Firm k S) (b : Firm k S') {p : Board k a}
    (f : p.exact S W) : p.exact S' W := by
  constructor
  · intro i
    obtain ⟨v,g⟩ := f.exists_arm i
    obtain ⟨w,t,_⟩ := up.carry h b g
    exact ⟨w,t⟩
  · intro d x y r t
    obtain ⟨w,g,m⟩ := up.inv.carry b h y
    exact f.covers d w g _ ((m _).mp t)
  · intro i x y r t
    obtain ⟨w,g,m⟩ := up.inv.carry b h y
    exact (m _).trans (f.leading i w g r t)
  intro i d x s y r t
  obtain ⟨w,g,m⟩ := up.inv.carry b h y
  exact f.strict i d w s g _ ((m _).mp t)

end Update

end Quiet

end
end FastLDMI.Global.Finder
