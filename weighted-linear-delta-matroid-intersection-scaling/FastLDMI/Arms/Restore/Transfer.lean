import FastLDMI.Arms.Restore.Geometry

/-! # Pull a nonzero residual probe back to a strict superset

No basis of a regular complement is required. The lifted radical
is orthogonal to J. Its correction therefore has contact with the
block proportional to the new one-source direction.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}


theorem Stage.transmit (p : Stage h B D J X s f)
    (o : Projection B C D J) (u : Used h B X s) (e : f = wire B X s)
    (q' : q ⊆ X.zone \ D)
    (l : flat B (s ∪ q) X.normal x) (m : Supp s (x-y)) (n : Supp q y) :
    f ⬝ᵥ y = 0 ∧ ∃ k : K, ∀ i ∈ q, (C *ᵥ y) i = k * f i := by
  have a : f ⬝ᵥ x = 0 := by
    rw [e,wire,dotProduct_comm,Star.alternate o.before]
    have w := ((u.packet.broken p.clean).flat X.normal).1.1
    rw [zero_dot (w.mono subset_union_left) (show Away (s ∪ q) (B *ᵥ x) from l.1.2),neg_zero]
  have j := zero_dot m p.away
  rw [dotProduct_comm,dotProduct_sub,a,zero_sub,neg_eq_zero] at j
  have h' : Rest X D s f y := ⟨n.mono q',j,x,
    ⟨l.1.1.mono (union_subset p.in_zone (q'.trans sdiff_subset)),l.2⟩,m⟩
  obtain ⟨z,r⟩ := o.project y (away_of_sub h'.side)
  obtain ⟨b,d⟩ := p.shift o r h' ⟨l.1.1.mono
    (union_subset p.in_zone (q'.trans sdiff_subset)),l.2⟩ m
  have v (i) (k : i ∈ s ∪ q) : (B *ᵥ x) i = 0 := l.1.2 i k
  obtain ⟨k,w⟩ := p.along b d u e (a := 0) (fun i t => by
    rw [mulVec_sub,Pi.sub_apply,r.killed i (p.sub t),v _ (mem_union_left _ t),sub_zero,zero_mul])
  refine ⟨j,k,fun i t => ?_⟩
  obtain ⟨n,m⟩ := mem_sdiff.mp (q' t)
  have z := w i n
  rwa [mulVec_sub,Pi.sub_apply,r.result _ m,v _ (mem_union_right _ t),sub_zero,
    zero_mul,zero_add] at z

theorem Stage.transfer (p : Stage h B D J X s f) (o : Projection B C D J)
    (u : Used h B X s) (e : f = wire B X s)
    (m : Packet h (X.zone \ D) q) (n : Away s r)
    (z : KernelTest C q f r) : KernelTest B (s ∪ q) X.normal r := by
  have y : Packet h X.zone (s ∪ q) := ⟨union_subset p.in_zone (m.sub.trans sdiff_subset),
    u.packet.whole.join m.whole,u.packet.nonempty.mono subset_union_left⟩
  rw [(y.broken p.clean).test]
  intro x g b d
  have v : Disjoint s q := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (m.sub j)).2 (p.sub i)
  obtain ⟨x,y,h,k,rfl⟩ := parts_sum v g.1
  have t : r ⬝ᵥ y = 0 := by
    rw [dotProduct_add,dotProduct_comm r x,zero_dot h n,zero_add] at d
    exact d
  obtain ⟨w,c,l⟩ := p.transmit o u e m.sub ⟨g,b⟩ (by simpa using h) k
  have a := z y c 0 k w t (fun i n => by rw [l _ n,zero_smul,add_zero];rfl)
  rw [a.1,add_zero] at g b ⊢
  have i : flat B s X.normal x := ⟨⟨h,fun j n => g.2 _ (mem_union_left _ n)⟩,b⟩
  obtain ⟨lam,rfl⟩ := u.line p.clean i
  have d : lam = 0 := by
    apply (z 0 lam 0 (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _) _).2.1
    intro i n
    have j : (B *ᵥ (lam • echo B s X.normal)) i = 0 := g.2 _ (mem_union_right _ n)
    rw [mulVec_smul] at j
    rw [e,wire,zero_smul,add_zero,j,mulVec_zero];rfl
  rw [d,zero_smul]

end FastLDMI.Arms.Restore
