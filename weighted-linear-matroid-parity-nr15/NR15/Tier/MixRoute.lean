import NR15.Tier.MixOrder
/-! Compact the mixed table in black-first order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace Hybrid
variable (b : Hybrid F) (α : Passes F σ) (β : SignedTerminal.Solver α)


abbrev route := Blend.route (b.blend α β) b.a.d.units
abbrev size := Tape.size (b.route α β)
abbrev black := Tape.dark (b.route α β)
abbrev loc (i : Fin b.n) := Tape.loc (b.route α β) i.val
abbrev original := Tape.src (b.route α β)
abbrev shade (i : Fin b.n) := Blend.shade (b.blend α β) i.val
def idAt (u : b.Plain α β) := b.loc α β (b.ref α β u)
def color (u : b.Plain α β) := b.shade α β (b.ref α β u)
def ink : b.Plain α β → Bool
  | .inl (.inl k) => Tags.tint (warehouse b.a.d.x) k
  | u => b.color α β u

theorem room : b.black α β ≤ b.size α β := Nat.le_add_right _ _
theorem small : b.size α β ≤ b.n := Tape.bound _ _ _

theorem numbered (k : Fin b.n) (m : k ∈ b.a.d.domain) :
    b.loc α β k < b.size α β ∧ b.original α β (b.loc α β k) = k.val ∧
    (b.loc α β k < b.black α β ↔ b.shade α β k = true) :=
  let a := Tape.forward b.n (b.a.d.allowed α β) (Blend.shades (b.blend α β))
    k.val k.isLt ((b.a.d.accepted α β k).mpr m)
  ⟨a.1,a.2.1,a.2.2.trans (by rw [Blend.shades,tab_in _ _ (show k.val < Blend.n _ from k.isLt)])⟩

theorem reads (j : ℕ) (l : j < b.size α β) :
    ∃ k ∈ b.a.d.domain, b.loc α β k = j ∧ b.original α β j = k.val := by
  obtain ⟨a,w,e⟩ := Tape.backward b.n (b.a.d.allowed α β) (Blend.shades (b.blend α β)) j l
  exact ⟨⟨_,a⟩,(b.a.d.accepted α β _).mp w,e,rfl⟩

theorem mapped : Set.BijOn (b.loc α β) b.a.d.domain {i | i < b.size α β} := by
  refine ⟨fun i h => (b.numbered α β i h).1,?_,?_⟩
  · intro i h j u e
    exact Fin.ext (((b.numbered α β i h).2.1.symm.trans
      (congrArg (b.original α β) e)).trans (b.numbered α β j u).2.1)
  intro j l
  obtain ⟨k,t,r,_⟩ := b.reads α β j l
  exact ⟨k,t,r⟩

theorem id_bij : Set.BijOn (b.idAt α β) {u | b.present α β u} {i | i < b.size α β} :=
  (b.mapped α β).comp (b.ref_bij α β)

theorem reverse_id (u : b.Plain α β) (h : b.present α β u) :
    b.original α β (b.idAt α β u) = (b.ref α β u).val :=
  (b.numbered α β _ ((b.back α β _ h).1)).2.1

theorem off_shade (k : Fin b.n) (h : b.on α β k ≠ true) :
    b.shade α β k = Tags.tint (warehouse b.a.d.x) k := by
  rw [shade,Blend.shade,ite_eq_right h]
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (b.a.d.black_iff k).symm)

theorem ink_bij (u : b.Plain α β) (h : b.present α β u) :
    b.idAt α β u < b.black α β ↔ b.ink α β u = true := by
  refine (b.numbered α β _ ((b.back α β _ h).1)).2.2.trans ?_
  rcases u with ((k|i)|⟨i,y⟩)
  · exact iff_of_eq (congrArg (· = true) (b.off_shade α β k
      (Bool.eq_false_iff.mp (b.off_unit α β k (b.a.d.private_axis k h)))))
  · exact Iff.rfl
  exact Iff.rfl

end Hybrid
end NR15.Tier.Market

