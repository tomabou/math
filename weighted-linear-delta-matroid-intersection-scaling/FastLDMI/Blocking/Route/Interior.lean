import FastLDMI.Blocking.Route.Neutral
import FastLDMI.Arms.Restore.Geometry
import FastLDMI.Arms.Restore.Cut

/-! The interior of an unselected site is unchanged.  A nonzero
remaining exterior product would make one of that site's packets
regular without using a singleton, by saturation. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms Arms.Dag Arms.TF Polar
open scoped symmDiff Matrix
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {h : V → V} {B C : Matrix V V K} {f g x y z : V → K}
  {s t u q D F U N : Finset V} {p r a b j l : V}
  {E E' : List (Arms.Slot V K)}

open Arms.Restore
variable {X : Arms.Site V K} {J : Set (V → K)}

def offset (B C : Matrix V V K) (X : Arms.Site V K) :=
  C X.pivot - B X.pivot

theorem interior_delta (k : Stage h B D J X ∅ 0) (o : Projection B C D J)
    (a : p ∈ X.zone) (b : r ∈ X.zone) :
    C p r - B p r =
      X.normal p * offset B C X r - offset B C X p * X.normal r := by
  have u := k.active.project (x:=Star.unitVec K p) (unit_supp a)
  have v := k.active.project (x:=Star.unitVec K r) (unit_supp b)
  have e := k.preserve o u v
  unfold Site.base at e
  simp only [Star.dot_unit,mulVec_sub,mulVec_smul,sub_dotProduct,
    smul_dotProduct,dotProduct_sub,dotProduct_smul,Star.unit_dot,smul_eq_mul] at e
  simp only [mulVec,Star.dot_unit] at e
  simp only [offset,Pi.sub_apply]
  rw [o.before.skew p X.pivot,o.after.skew p X.pivot,
    o.before.diag,o.after.diag] at e
  linear_combination e

theorem interior_probe (k : Stage h B D J X ∅ 0) (o : Projection B C D J)
    (p : Supp t z) (a : t ⊆ X.zone) (m : Null C t z) :
    ∀ i ∈ t, (B *ᵥ z) i =
      ((-(offset B C X ⬝ᵥ z)) • X.normal + (X.normal ⬝ᵥ z) • offset B C X) i := by
  intro i n
  have v := support_dot p (v:=C i - B i)
    (w:=X.normal i • offset B C X - offset B C X i • X.normal)
    (fun j y => interior_delta k o (a n) (a y))
  rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,
    dotProduct_comm z (C i),dotProduct_comm z (B i)] at v
  change B i ⬝ᵥ z = _
  have c : C i ⬝ᵥ z = 0 := m.2 i n
  rw [c,dotProduct_comm z,dotProduct_comm z,smul_eq_mul,smul_eq_mul] at v
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination -v

theorem unchanged (k : Stage h B D J X ∅ 0) (o : Projection B C D J)
    (c : Clean h C X.zone) : Agree B C X.zone := by
  have a : X.off (offset B C X) := by
    by_contra w
    obtain ⟨t,s,p,l⟩ := k.active.power _ w
    have q := k.clean.broken s p (nonempty_of_test l)
    apply (nonempty_of_test l).ne_empty
    apply c.none _ s p
    intro z m
    have e := interior_probe k o m.1 s m
    obtain ⟨u,g,n⟩ := q.pole (offset B C X)
    obtain ⟨v,h,d⟩ := q.pole X.normal
    have x := functional o.before g.1 m.1 e
    have y := functional o.before h.1 m.1 e
    rw [g.2,mul_zero,add_zero] at x
    rw [h.2,mul_zero,zero_add] at y
    have i := neg_eq_zero.mp ((mul_eq_zero.mp x).resolve_right (fun f => n (tested l _ g.1 f g.2)))
    have j := (mul_eq_zero.mp y).resolve_right (fun f => d (tested l _ h.1 h.2 f))
    have d := l z 0 0 m.1 j i (by simpa [i,j] using e)
    exact fun _ => congrFun d.1 _
  intro i l j n
  have v := interior_delta k o l n
  rw [a _ l,a _ n] at v
  exact (sub_eq_zero.mp (v.trans (by ring))).symm

end
end FastLDMI.Blocking.Route
