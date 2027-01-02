import NR53.PostedMove

/-! Group every already confirmed contact of the new direction in
one operation. Membership is keyed by the passive axis, which can
be compared as an index. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} (R : Hubs D H)
  (M : Table F H I) (L : Posted F I) (i j : I)

def Posted.sees (L : Posted F I) (D : Family F I U) (i j : I) :=
  L.used j ∧ L.v j ⬝ᵥ D.B *ᵥ L.v i ≠ 0

def label (i : I) := (M (R.ofAxis i)).pin
def collect (p : I) :=
  p = R.label M i ∨ ∃ j, L.sees D i j ∧ p = R.label M j
def conflict := ∃ j, L.sees D i j ∧ R.label M j ≠ R.label M i
def Keeps (k : H) := hit M (R.collect M L i) k ∧
  ∀ l, hit M (R.collect M L i) l → (M k).time ≤ (M l).time
def weld (k : H) : Table F H I :=
  if R.conflict M L i then merge M k (R.collect M L i) else M

variable {R M L i j} {k l : H} {E : R.Resolution}
theorem Board.pin_eq (b : Board E M) (h : (M k).pin = (M l).pin) : M k = M l :=
  b.eq (congrArg R.ofAxis h)

omit [Fintype U] in
theorem weld_congr (h : M k = M l) (a : H) :
    R.weld M L i a k = R.weld M L i a l := by
  unfold weld
  split
  · exact merge_congr h
  · exact h

omit [Fintype U] in
theorem collect_self : hit M (R.collect M L i) (R.ofAxis i) := Or.inl rfl

omit [Fintype U] in
theorem collect_hit (e : L.sees D i j) :
    hit M (R.collect M L i) (R.ofAxis j) := Or.inr ⟨j,e,rfl⟩

theorem Board.weld_hit (b : Board E M) (e : L.sees D i j) (a : H) :
    R.weld M L i a (R.ofAxis i) = R.weld M L i a (R.ofAxis j) := by
  unfold weld; split
  · rw [merge,merge,ite_eq_left collect_self,ite_eq_left (collect_hit e)]
  next u =>
    apply b.pin_eq
    by_contra v
    exact u ⟨j,e,Ne.symm v⟩

namespace Ledger
variable (a : Ledger E M L) (h : L.used i)
include a h

theorem mates (v : hit M (R.collect M L i) l) :
    (M l).live ∧ E.together l (R.ofAxis i) := by
  rcases v with s|⟨j,w,p⟩
  · have d : M l = M (R.ofAxis i) := a.board.pin_eq s
    exact ⟨d.symm ▸ (a.permits _ h).1,a.board.same d⟩
  · have d : M l = M (R.ofAxis j) := a.board.pin_eq p
    have m := E.collision (a.located w.1) (a.space _ w.1) (a.located h) (a.space _ h) w.2
    exact ⟨d.symm ▸ (a.permits _ w.1).1,E.eqv.trans (a.board.same d) m.2⟩

theorem possible (p : R.Keeps M L i k) (q : R.conflict M L i) :
    Compatible E M k (R.collect M L i) := by
  have u := a.mates h p.1
  obtain ⟨j,w,_⟩ := q
  have m := E.collision (a.located w.1) (a.space _ w.1) (a.located h) (a.space _ h) w.2
  exact ⟨a.board,u.1,p.1,fun {_} t => (a.mates h t).1,fun {_} t => p.2 _ t,
    fun {_} t => E.eqv.trans (a.mates h t).2 (E.eqv.symm u.2),
    (E.same u.2).mpr ((E.same m.2).mp m.1)⟩

theorem welded (p : R.Keeps M L i k) : Ledger E (R.weld M L i k) L := by
  unfold weld
  split
  next q => exact a.coalesce (a.possible h p q)
  · exact a

end Ledger
end NR53.Skew.Hubs
