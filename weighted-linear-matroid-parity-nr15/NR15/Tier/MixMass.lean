import NR15.Tier.MixGrade
import NR15.Root.RC2
/-! The total black mass counts real rows only. An isolated white
pair still has one arm, and cannot support a rank tie. -/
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


abbrev mass (i : b.J) := rows (b.a.d.box i)

theorem weights (i : b.J) (h : i ∈ Slots.thin b.mass b.a.gate) (y : b.Y α β i) :
    b.rank α β i y = (b.labels α β i y).card :=
  b.small_card α β (Finset.mem_filter.mp h).2 y

theorem order_rank (i : b.J) (h : i ∉ Slots.thin b.mass b.a.gate) :
    Function.Injective (b.rank α β i) :=
  b.big_rank α β fun e => h (Finset.mem_filter.mpr ⟨mem_univ i,e⟩)

theorem arms (i : b.J) : Fintype.card (b.Y α β i) = 2*pairs (b.a.d.box i) :=
  (Fintype.card_fin _).trans (b.a.d.extents α β i)

theorem positive (i : b.J) : 1 ≤ Fintype.card (b.Y α β i) - 1 := by
  rw [b.arms]
  have := b.a.d.correct.nonempty b.a.d.c i
  change 0 < pairs (b.a.d.box i) at this
  omega

theorem no_row (i : b.J) (h : b.mass i = 0) :
    Fintype.card (b.Y α β i) = 2 := by
  have u : pairs (b.a.d.box i) = 1 :=
    (b.a.d.localize i).site.tiny b.a.d.shelved h
  rw [b.arms,u]

theorem zero_gate (h : b.a.gate = 0) (i : b.J) : Function.Injective (b.rank α β i) := by
  by_cases g : b.Big i
  · exact b.big_rank α β g
  have l : b.mass i ≤ b.a.gate := not_not.mp g
  have a : (b.a.d.outcome α β i).1 = 2 :=
    (Fintype.card_fin _).symm.trans (b.no_row α β i (by omega))
  intro j k e
  by_cases p : b.o α β i = j
  · exact p.symm.trans ((b.rank_iff α β i k).mp
      (e.symm.trans ((b.rank_iff α β i j).mpr p)))
  by_cases q : b.o α β i = k
  · exact (p ((b.rank_iff α β i j).mp
      (e.trans ((b.rank_iff α β i k).mpr q)))).elim
  change Fin (b.a.d.outcome α β i).1 at j k
  have r := (b.o α β i).isLt
  have s := mt Fin.ext p
  have t := mt Fin.ext q
  exact Fin.ext (by omega)

open NR53.Phys.Bands

theorem total : ∑ i, b.mass i ≤ Digit.height b.a.d.x := by
  let f (i : b.J) := Bands.rows (Level.row b.a.X b.n)
    (Bands.fiber (currentPin b.n b.a.X) (pivot i))
  have m : b.mass = fun i => (f i).card := funext b.a.dims
  have d : (↑(univ : Finset b.J) : Set b.J).PairwiseDisjoint f := by
    intro i _ j _ h
    refine disjoint_left.mpr ?_
    intro k u v
    have a := (in_rows.mp u).1
    have c := (in_rows.mp v).1
    simp only [Bands.fiber] at a c
    exact h (key_inj (congrArg Fin.val (a.symm.trans c)))
  have q : (univ.biUnion f).image Fin.val ⊆ range (Digit.height b.a.d.x) := by
    intro j h
    obtain ⟨k,a,rfl⟩ := mem_image.mp h
    obtain ⟨i,_,t⟩ := mem_biUnion.mp a
    exact mem_range.mpr (Level.row_iff.mp (in_rows.mp t).2)
  have r := card_le_card q
  rw [card_image_of_injective _ Fin.val_injective,card_biUnion d,card_range] at r
  rw [m]
  exact r

theorem multi :
    (univ.filter (fun i : b.J => 1 < Fintype.card (b.Y α β i) - 1)).card ≤
      Digit.height b.a.d.x := by
  let T := univ.filter (fun i : b.J => 1 < Fintype.card (b.Y α β i) - 1)
  have e (i : b.J) (t : i ∈ T) : 1 ≤ b.mass i := by
    by_contra g
    have u := b.no_row α β i (by omega)
    have q := (mem_filter.mp t).2
    omega
  apply le_trans _ b.total
  have v : T.card = ∑ _i ∈ T, 1 := by simp
  rw [v]
  exact (sum_le_sum e).trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)

end Hybrid
end NR15.Tier.Market
