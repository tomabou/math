import FastLDMI.Tier.Tiny.Raise

/-! # The marked repair lemma applies at every affected bottom -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {v : Twig V K} {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


open Isle
namespace Pocket
variable (p₀ : Pocket m P Y C h x L) (s : Raise P Q D J)
    (r : (D ∩ C).Nonempty)
include p₀ s r

theorem ordinary : ∀ i ∈ C, P.mate i ≠ i := by
  intro i y e
  obtain ⟨j,w⟩ := r
  obtain ⟨d,v⟩ := mem_inter.mp w
  have a := p₀.stored.face.isolated _ y e _ v
  subst i
  exact s.real _ d e

theorem given
    (b : Tag m D P.mate P.pay (inside C) h x.q (x.nodes h)) :
    ∃ X : Matrix V V K, Alt X ∧ Component (inside C) L X ∧
      FastLDMI.Small.Given m 4 (P.plain X) (Q.plain X) C (D ∩ C) h x (zBlock L) := by
  obtain ⟨X,a,g,u⟩ := p₀.forest
  refine ⟨X,a,g,⟨u,p₀.normal,p₀.stored.face.center,p₀.one,p₀.ordinary s r,
    p₀.bound,s.monotone _ a,?_,r,inter_subset_right,?_,?_,s.total _,?_⟩⟩
  · exact fun i _ => (s.even i).trans (s.even _).symm
  · intro i y
    change P.mate i ∈ D ∩ C ↔ _
    have v : P.mate i ∈ C := p₀.stored.face.mate _ y
    rw [mem_inter,mem_inter,s.closed,and_iff_left v,and_iff_left y]
  · intro i y d
    exact s.old _ (fun w => d (mem_inter.mpr ⟨w,y⟩))
  have w : Tag m (D ∩ C) (P.plain X).mate (P.plain X).pay (inside C) h x.q (x.nodes h) :=
    b.adjust (fun i y => by rw [mem_inter,and_iff_left (show i∈C from y)]) (fun _ _ => rfl) (fun _ _ => rfl)
  have b₀ : Inventory.size (inside C) < m := by
    rw [Track.measure (c:=inside C) (C:=C) (fun _ => Iff.rfl)]
    exact p₀.bound
  exact w.marked b₀ a (p₀.stored.real p₀.empty g a)

end Pocket

end
end FastLDMI.Tier.Tiny
