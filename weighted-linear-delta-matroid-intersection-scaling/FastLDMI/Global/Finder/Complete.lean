import FastLDMI.Global.Finder.Total
import FastLDMI.Global.Finder.Physical

/-! # Every physical position is occupied in an unrestricted component -/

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


theorem Firm.pick (u : Firm k S) (w : ∀ d, W d) (n : r ≠ 0) :
    ∃ d v, proposal k S W d v ∧ Arms.Point.reads v r := by
  obtain ⟨P,⟨d,j,e⟩,t⟩ := u.full.tests _ n
  obtain ⟨z,h⟩ := u.full.lines P ⟨d,j,e⟩
  exact ⟨d,⟨P,z,e.plane,h⟩,⟨w d,j,e⟩,h.tests.mp t⟩

theorem Board.complete {u : Record V K} (p : Board k u)
    (a : p.exact S W) (f : Firm k S) (w : ∀ d, W d) :
    u.indices = univ := by
  let E : Matrix V V K := Matrix.of fun i => if i ∈ u.indices then u.vector i else 0
  have inj : Function.Injective E.mulVec := by
    intro y z m
    by_contra n
    obtain ⟨d,v,h,t⟩ := f.pick w (sub_ne_zero.mpr n)
    obtain ⟨i,q⟩ := a.covers d v h _ t
    have eq := congrFun m i
    change E i ⬝ᵥ y = E i ⬝ᵥ z at eq
    rw [show E i.val = u.vector i from if_pos i.property] at eq
    apply q
    change (y-z) ⬝ᵥ u.vector i.val = 0
    rw [dotProduct_comm,dotProduct_sub,eq,sub_self]
  obtain ⟨y,e⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp inj) (fun _ => 1)
  apply eq_univ_of_forall
  intro i
  by_contra n
  have t : E i ⬝ᵥ y = 1 := congrFun e i
  rw [show E i = 0 from if_neg n,zero_dotProduct] at t
  exact zero_ne_one t

end
end FastLDMI.Global.Finder
