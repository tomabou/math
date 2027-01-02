import NR15.Tier.MixChoice
/-! A large-star flag label has the same support bound as the
small-star tiers. Nonvanishing places the label below the top
nonempty flip-count layer, independently of its flag rank. -/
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


open Submodule

theorem catalog_live {L I V : Type} [DecidableEq L] [AddCommGroup V] [Module F V]
    {real : Finset L → V → Prop} {v : I → V} {k : I → ℕ} {l : I → Finset L}
    (c : Catalog F real v l k) (h : LinearIndependent F v)
    (i : I) {x : V} (u : real (l i) x) : x ≠ 0 := by
  intro e
  have m : v i ∈ high F v k i := ((c.leading i x u).eq le_rfl).mp
    (e.symm ▸ Submodule.zero_mem _)
  apply linearIndependent_iff_notMem_span.mp h i
  refine span_mono ?_ m
  rintro _ ⟨j,g,rfl⟩
  exact ⟨j,⟨Set.mem_univ _,fun e => (show k i < k j from g).ne (congrArg k e.symm)⟩,rfl⟩

theorem live (i : b.J) (y : (b.old i).Slot) :
    b.a.d.raw i ((b.old i).issues y) ≠ 0 := by
  have h := (b.valid i).pack
  obtain ⟨x,t⟩ := h.terms.actual y
  rw [b.cal.complete i _ x t]
  exact catalog_live h.terms h.indep y t

theorem small_label (i : b.J) (y : b.Y α β i) :
    (b.a.d.labels α β i y).card ≤ 2*Digit.height b.a.d.x+2 :=
  (b.a.d.read_card α β i y).symm.le.trans (b.a.d.slip_small α β i y)

include α β in
theorem large_label (i : b.J) (y : (b.old i).Slot) :
    ((b.old i).issues y).card ≤ 2*Digit.height b.a.d.x+2 := by
  by_contra e
  apply b.live i y
  have u := b.a.d.tiers α β i
  let k := ((b.old i).issues y).card
  have a : above F (b.a.d.raw i ∘ b.a.d.labels α β i) (Finset.card ∘ b.a.d.labels α β i) k ≤ ⊥ := by
    apply above_le
    intro z t
    exact (e (t.trans (b.small_label α β i z))).elim
  rw [u.complete] at a
  exact a (mem_above F (b.a.d.raw i) (w:=Finset.card) (y:=(b.old i).issues y) le_rfl)

include α β in
theorem marks {i : b.J} (g : b.Big i) (k : Fin (b.old i).n) :
    let L := Mixed.labels b.w (b.θ i k).val
    L.1 ≤ 2*Digit.height b.a.d.x+2 ∧ Sparse.touched b.a.d.t.pairs L = (b.old i).marks k := by
  have e := b.shown.marks i g k
  refine ⟨e.2.le.trans (card_image_le.trans (b.large_label α β i (some k))),?_⟩
  ext j
  rw [Sparse.mem_touch]
  show (∃ r, r < _ ∧ _ = j.val) ↔ _
  have m := e.1
  have u : j.val ∈ DNS.RangeCheck.support (Mixed.labels b.w (b.θ i k).val) ↔
      j ∈ (b.old i).marks k := by
    rw [m]
    simp [Fin.val_inj]
  rw [← u,DNS.RangeCheck.support,mem_image]
  simp

end Hybrid
end NR15.Tier.Market

