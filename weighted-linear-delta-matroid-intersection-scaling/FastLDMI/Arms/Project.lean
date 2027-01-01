import FastLDMI.Arms.Turn

/-! # Opening the final site as a pair of columns, term by term -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Portal Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u q : Finset V} {f g a b x y : V → K}
    {X A : Site V K} {L M P : List (Site V K)} {p : Portal V K}
    {D E : List (Slot V K)}

theorem Tape.correct (d : Tape h B P q D) (m : March h B s P t)
    (k : Clean h B s) (j : Packet h t u) (v : Twin B u x y) :
    Packet h s (q ∪ u) ∧ Twin B (q ∪ u) (turn D x y).1 (turn D x y).2 := by
  induction d generalizing s with
  | nil =>
    rw [m.last]
    rw [empty_union]
    exact ⟨j,v⟩
  | skip _ ih =>
    obtain ⟨_,l,rfl,c,r⟩ := m.step
    obtain ⟨z,w⟩ := ih r (c.clean l k)
    exact ⟨⟨z.sub.trans subset_union_right,z.whole,z.nonempty⟩,w⟩
  | pick p _ ih =>
    obtain ⟨_,l,rfl,c,r⟩ := m.step
    have e := c.clean l k
    obtain ⟨z,w⟩ := ih r e
    rw [union_assoc]
    exact ⟨⟨union_subset_union p.sub z.sub,p.whole.join z.whole,
      p.nonempty.mono subset_union_left⟩,
      w.prepend (c.restrict p.sub z.sub)
        (p.broken (k.restrict subset_union_left l.whole)) (z.broken e)⟩

def Site.base (X : Site V K) : V → K := Star.unitVec K X.pivot

theorem Site.Active.project (a : X.Active h B) (m : Supp X.zone x) :
    X.inside (x - (X.normal ⬝ᵥ x) • X.base) := by
  refine ⟨fun i n => ?_,?_⟩
  · have z : i ≠ X.pivot := fun v => n (v.symm ▸ a.mem)
    simp [m i n,Site.base,z]
  rw [dotProduct_sub,dotProduct_smul,Site.base,Star.dot_unit,a.one,
    smul_eq_mul,mul_one,sub_self]

theorem Wall.project (w : Wall p [X]) (a : X.Active h B)
    (m : Supp X.zone x) (n : Supp X.zone y) :
    p.det x y = p.det X.base (wedge X.normal x y) := by
  have h := w _ (.head _) _ (.head _) _ _ (a.project m) (a.project n)
  rw [wedge_det]
  unfold Portal.det at h ⊢
  simp only [map_sub,map_smul] at h
  simp only [Algebra.smul_def] at h
  linear_combination h

theorem Wall.open_last
    (w : Wall ((start f g).process h B P) [X]) (a : X.Active h B)
    (d : Tape h B P q D) (m : March h B s P t) (sub : X.zone ⊆ t)
    (k : Clean h B s) (j : Packet h X.zone u) (v : Twin B u x y) :
    KernelTest B (q ∪ u) f g ↔ value f g D X.base (wedge X.normal x y) ≠ 0 := by
  have r := d.path _ (w.project a (v.left.mono j.sub) (v.right.mono j.sub))
  rw [start_det,start_det] at r
  exact ((d.correct m k ⟨j.sub.trans sub,j.whole,j.nonempty⟩ v).2.rep f g).trans (by rw [r];rfl)

end FastLDMI.Arms
