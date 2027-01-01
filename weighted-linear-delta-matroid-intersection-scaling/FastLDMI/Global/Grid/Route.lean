import FastLDMI.Mount.Code
import FastLDMI.Pulse.Left
import FastLDMI.Pulse.Sum

/-! # Growing a connected set of visited vertices -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Spans
open Numeric Numeric.Entry Distance Arbor Pulse
noncomputable section
variable {T W I K : Type} [DecidableEq W]
  {B : Numeric.Tree T W} {e f r u v w : W} {D : MatrixD (Axes T I) W}
  {seen : W → Bool} {n : ℕ} {S : Initial T W I K}

def route (B : Numeric.Tree T W) (x y : W) := B.edges.filter (fun i => B.split i x y)

theorem other_bit (x y z : Bool) (h : x ≠ y) (a : z ≠ y) : x = z := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem along (g : B.Link e v u) (t : B.split e v w) :
    (route B u w).card < (route B v w).card := by
  have o : B.side e u = B.side e w := (other_bit _ _ _ (Ne.symm g.separates) (Ne.symm t))
  refine Finset.card_lt_card ⟨fun f j => ?_,fun a => ?_⟩
  · obtain ⟨h,n⟩ := mem_filter.mp j
    have r : f ≠ e := by intro r; subst f; exact n o
    have d := g.same (Numeric.Tree.mem_edges.mpr ⟨r,h⟩)
    exact mem_filter.mpr ⟨h,fun eq => n (d.symm.trans eq)⟩
  have x := mem_filter.mp (a (show e ∈ route B v w from mem_filter.mpr ⟨g.edge,t⟩))
  exact x.2 o

def frontier (B : Numeric.Tree T W) (seen : W → Bool) (e : W) :=
  e ∈ B.edges ∧ seen (B.src e) ≠ seen (B.dst e)

def missing (B : Numeric.Tree T W) (seen : W → Bool) :=
  B.verts.filter fun i => seen i = false

theorem accessible (b : B.Shape) (a : r ∈ B.verts) (g : seen r = true)
    (p : (missing B seen).Nonempty) : ∃ e, frontier B seen e := by
  obtain ⟨v,mem,small⟩ := exists_min_image (missing B seen) (fun x => (route B x r).card) p
  obtain ⟨i,j⟩ := mem_filter.mp mem
  have ne : v ≠ r := by intro k; subst v; rw [g] at j; contradiction
  obtain ⟨e,⟨h,d,t⟩,_⟩ := b.route _ i _ a ne
  refine ⟨e,h,?_⟩
  intro z
  rcases d with l|l
  · have y : B.Link e v (B.dst e) := ⟨b,h,.inl ⟨l,rfl⟩⟩
    have s : B.dst e ∈ missing B seen := mem_filter.mpr ⟨b.dst_mem _ h,by rw [← z,l,j]⟩
    exact (along y t).not_ge (small _ s)
  have y : B.Link e v (B.src e) := ⟨b,h,.inr ⟨rfl,l⟩⟩
  have s : B.src e ∈ missing B seen := mem_filter.mpr ⟨b.src_mem _ h,by rw [z,l,j]⟩
  exact (along y t).not_ge (small _ s)

theorem extend_metric (g : B.Link e u v) (q : W) :
    B.metric q v = if B.split e q v then B.metric q u + B.len e
      else B.metric q u - B.len e := by
  have a : (∑ f ∈ B.edges.erase e, if B.split f q v then B.len f else 0) =
      ∑ f ∈ B.edges.erase e, if B.split f q u then B.len f else 0 := by
    refine sum_congr rfl fun f h => ?_
    have k := g.same (show f ∈ (B.contract e u v).edges from h)
    simp [Tree.split,k]
  have l := g.separates
  unfold Numeric.Tree.metric
  rw [← sum_erase_add _ _ g.edge,← sum_erase_add B.edges (fun f => if B.split f q u then B.len f else 0)
    g.edge,a]
  by_cases d : B.split e q v
  · have r : ¬B.split e q u := fun n => n (other_bit _ _ _ d l)
    simp [d,r]
  have r : B.split e q u :=
    fun n => d (by intro w; exact l (n.symm.trans w))
  simp [d,r]

end
end FastLDMI.Global.Spans
