import GMP.Panels.DivideRestrict

namespace GMP.Panels.Subdivision

open Finset Sum Matrix Equiv UMP.Augment

variable {X I C : Type} [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I]
  {A : Matrix X X Bit} {m : X → X} {b : X → Prop} {s : Finset I} {σ : Perm I}

theorem count [DecidablePred b] (H : Divisible A m b)
    (F : Finset C) (occurs : Finset X → C → Prop)
    (blocked : ∀ U, Section A m U → ∃ c ∈ F, occurs U c)
    (common : ∀ U V, Section A m U → Section A m V → ∀ c ∈ F,
      occurs U c → occurs V c → ¬Disjoint U V) :
    (univ.filter (fun x => m x = x)).card ≤ 2 * F.card := by
  obtain ⟨d⟩ := H.axes
  obtain ⟨a,b,c⟩ := d.mirrors H
  obtain ⟨σ,P,parts,apart,_,eq,_⟩ := subdivision a b c (d.regular H)
  have ok (s : ↥P) := d.section_of H (parts s.val s.property)
  have mark (s : ↥P) : ∃ c : ↥F, occurs (d.points σ s.val) c.val := by
    obtain ⟨c,e,z⟩ := blocked _ (ok s)
    exact ⟨⟨c,e⟩,z⟩
  choose mark hit using mark
  have inj : Function.Injective mark := by
    intro s t e
    apply Subtype.ext
    by_contra diff
    have blocked := common _ _ (ok s) (ok t) _ (mark s).property (hit s) (e.symm ▸ hit t)
    exact blocked (d.disjoint (apart s.property t.property diff))
  rw [← d.fixed_count H,← eq]
  apply Nat.mul_le_mul_left
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective mark inj

end GMP.Panels.Subdivision

