import FastLDMI.Small.Blocks

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}
variable {S : V → Answer V K} {Z : V → Matrix V V K}

namespace Children
variable (w : Children r P Q C x L S Z)
include w

theorem where_mem (p : i ∈ C) : unionM x.m S i ∈ part C x.m (x.m i) :=
  (w.known _ (source w.old.toSurface p)).forest.internal (mem_part.mpr ⟨p,rfl⟩)

theorem domain (p : i ∈ C) : unionM x.m S i ∈ C := (mem_part.mp (w.where_mem p)).1
theorem returns (p : i ∈ C) : x.m (unionM x.m S i) = x.m i := (mem_part.mp (w.where_mem p)).2

theorem refines (p : i ∈ C) (d : j ∈ C) (g : unionM x.m S i = unionM x.m S j) :
    x.m i = x.m j := (w.returns p).symm.trans ((congrArg _ g).trans (w.returns d))

theorem fixed (p : i ∈ C) : unionM x.m S (unionM x.m S i) = unionM x.m S i := by
  unfold unionM at *
  have m := w.returns p
  unfold unionM at m
  rw [m]
  exact (w.known _ (source w.old.toSurface p)).forest.fixed _ (mem_part.mpr ⟨p,rfl⟩)

theorem region_eq (p : i ∈ C) :
    region (inside C) (unionM x.m S) (unionM x.m S i) =
      region (inside (part C x.m (x.m i))) (S (x.m i)).out.m ((S (x.m i)).out.m i) := by
  ext j; constructor
  · rintro ⟨a,t⟩
    have g := w.refines a p t
    refine ⟨mem_part.mpr ⟨a,g⟩,?_⟩
    unfold unionM at t; rwa [g] at t
  rintro ⟨a,t⟩
  obtain ⟨c,g⟩ := mem_part.mp a
  exact ⟨c,by simp only [unionM,g,t]⟩

theorem block (p : i ∈ C) (v : j ∈ C) (n : blockMap x.m Z i j ≠ 0) :
    unionM x.m S i = unionM x.m S j := by
  have d : x.m i = x.m j := by by_contra a; exact n (if_neg a)
  simp only [blockMap,of_apply,if_pos d] at n
  unfold unionM; rw [← d]
  exact (w.known _ (source w.old.toSurface p)).forest.block _ _
    (mem_part.mpr ⟨p,rfl⟩) (mem_part.mpr ⟨v,d.symm⟩) n

theorem stored (p : i ∈ C) :
    Real Q (region (inside C) (unionM x.m S) (unionM x.m S i)) (unionM x.m S i)
      (unionQ x.m S) (blockMap x.m Z) ((S (x.m (unionM x.m S i))).out.nodes (unionM x.m S i)) := by
  rw [w.returns p]
  apply ((w.known _ (source w.old.toSurface p)).forest.stored i
    (mem_part.mpr ⟨p,rfl⟩)).congr (w.region_eq p)
  constructor
  · intro j n; rw [unionQ,(mem_part.mp n.1).2]
  intro j k a b
  simp only [blockMap,of_apply,(mem_part.mp a.1).2,(mem_part.mp b.1).2,if_true]

theorem clipped (p : i ∈ C) :
    Tier.Clipped r .empty (region (inside C) (unionM x.m S) (unionM x.m S i))
      (unionM x.m S i) ((S (x.m (unionM x.m S i))).out.nodes (unionM x.m S i)) := by
  rw [w.returns p,w.region_eq p]
  exact (w.known _ (source w.old.toSurface p)).normal i (mem_part.mpr ⟨p,rfl⟩)

theorem price (s : Span (inside C) e) :
    Bounds e x.q (unionQ x.m S) L (blockMap x.m Z) 0 (increase P Q e) := by
  constructor
  · intro i j n
    have v : x.m (e i) = x.m (e j) := ((w.old.localMap s).mul (block_local Z x.m e).inv) n
    have t := (w.known _ (source w.old.toSurface (s.mem i))).above (child_span s _ _) |>.down
    rw [← w.forward s] at t
    simp only [unionQ,← v]
    exact t (i:=⟨i,rfl⟩) (j:=⟨j,v.symm⟩) n
  intro i j n
  have v : x.m (e i) = x.m (e j) := ((block_local Z x.m e).mul (w.old.localMap s).inv) n
  have t := ((w.known _ (source w.old.toSurface (s.mem i))).above (child_span s _ _)).up
  rw [← w.reverse s] at t
  have z := t (i:=⟨i,rfl⟩) (j:=⟨j,v.symm⟩) n
  rw [increase_eq _ _ (child_span s _ _)] at z
  rw [increase_eq _ _ s]
  exact z.trans (add_le_add_right (extra_mono w.raise (smaller ..)) _)

end Children


end
end FastLDMI.Small
