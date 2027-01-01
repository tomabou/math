import LDMI.Fork

/-! Routes are masks. Each union below can be tabulated using the
inverse table of the (injective) owner map on a trail. -/

open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] {x y i j k h u v : V} {t : Wood V}
  {P Q T S R L : Finset V}
set_option linter.unusedSectionVars false

namespace Wood

def upto (t : Wood V) (P : Finset V) (y : V) := P.filter fun i => ¬t.lt y i
def fromAt (t : Wood V) (P : Finset V) (y : V) := P.filter fun i => ¬t.lt i y

@[simp,grind =] theorem mem_upto : i ∈ t.upto P y ↔ i ∈ P ∧ ¬t.lt y i := mem_filter
@[simp,grind =] theorem mem_fromAt : i ∈ t.fromAt P y ↔ i ∈ P ∧ ¬t.lt i y := mem_filter

def span (t : Wood V) (P : Finset V) (h x : V) (T : Finset V) :=
  (P.erase h).biUnion (fun i => t.base (t.own i)) ∪ (P.erase x).biUnion t.last ∪ T

def run (t : Wood V) (P : Finset V) (h x : V) := t.span P h x (t.last x)

theorem span_one (t : Wood V) (x : V) (T : Finset V) :
    t.span {x} x x T = T := by simp [span]

theorem span_cons (t : Wood V) (e : t.up i = h) (hi : i ∈ P) (hx : x ∈ P)
    (n : h ∉ P) (T : Finset V) :
    t.span (insert h P) h x T =
      t.stepSet (t.own h) (t.own i) ∪ t.span P i x T := by
  have a : t.takeOut (t.own h) (t.par (t.own i)) = t.last h := by
    change t.takeOut _ (t.up i) = _
    rw [e]; rfl
  have b : ((insert h P).erase h).biUnion (fun j => t.base (t.own j)) =
      t.base (t.own i) ∪ (P.erase i).biUnion (fun j => t.base (t.own j)) := by
    rw [show (insert h P).erase h = insert i (P.erase i) by grind,biUnion_insert]
  rw [span,b,show (insert h P).erase x = insert h (P.erase x) by grind,biUnion_insert,
    stepSet,a,span]
  ac_rfl
end Wood

variable [Fintype V] [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]
  {I : Problem V K W} {r : State V K W} {z : Site V}

namespace Trail

variable (p : Trail t h x P) (a : Forest I r z t)
include p a

theorem front (hy : y ∈ P) : Trail t h y (t.upto P y) := by
  induction p with
  | one e =>
    have m := mem_singleton.mp hy
    subst y; rw [show t.upto {h} h = {h} by have := a.ord.irrefl _ e; grind]
    exact .one e
  | @add x S hx hs prev ih =>
    rcases mem_insert.mp hy with eq|hy
    · subst y
      have g := Trail.add hx hs prev
      have eq : t.upto (insert x S) x = insert x S := by
        ext i
        rw [Wood.mem_upto,and_iff_left_iff_imp]
        intro hi
        by_cases ne : i = x
        · subst i; exact a.ord.irrefl _ hx
        exact a.ord.asymm (g.act hi) hx (g.last a hi ne)
      rw [eq]; exact g
    have e := prev.new_end a hx hs
    have n : y ≠ x := fun m => e (by rw [← m]; exact t.arc_mem hy)
    have b := (Trail.add hx hs prev).last a (mem_insert_of_mem hy) n
    rw [show t.upto (insert x S) y = t.upto S y by ext; grind]
    exact ih hy

theorem back (hy : y ∈ P) : Trail t y x (t.fromAt P y) := by
  induction p with
  | one e =>
    have m := mem_singleton.mp hy
    subst y; rw [show t.fromAt {h} h = {h} by have := a.ord.irrefl _ e; grind]
    exact .one e
  | @add x S hx hs prev ih =>
    have g := Trail.add hx hs prev
    have e := prev.new_end a hx hs
    have nx : x ∉ S := fun m => e (t.arc_mem m)
    rcases mem_insert.mp hy with eq|hy
    · subst y
      rw [show t.fromAt (insert x S) x = {x} by
        have u : ∀ i ∈ S, t.lt i x :=
          fun i hi => g.last a (mem_insert_of_mem hi) (fun n => nx (n ▸ hi))
        have := a.ord.irrefl _ hx; grind]
      exact .one hx
    have n : y ≠ x := fun m => nx (m ▸ hy)
    have b := a.ord.asymm (prev.act hy) hx (g.last a (mem_insert_of_mem hy) n)
    rw [show t.fromAt (insert x S) y = insert x (t.fromAt S y) by grind]
    exact .add hx hs (ih hy)

theorem uncons : (x = h ∧ P = {h}) ∨
    ∃ i Q, Trail t i x Q ∧ t.own i ∈ t.seen ∧ t.up i = h ∧ h ∉ Q ∧ P = insert h Q := by
  induction p with
  | one => exact Or.inl ⟨rfl,rfl⟩
  | @add x S hx hs prev ih =>
    right
    have n : h ≠ x := by
      intro e
      exact prev.new_end a hx hs (by rw [← e]; exact t.arc_mem prev.start)
    rcases ih with ⟨e,eq⟩|⟨i,Q,v,u,m,b,w⟩
    · exact ⟨x,{x},.one hx,hs,e,by simp [n],by rw [eq]; grind⟩
    · exact ⟨i,insert x Q,.add hx hs v,u,m,by grind,by grind⟩

theorem line_aux (n : ℕ) (e : P.card ≤ n) (T : Finset V) :
    Line t (t.own x) T (t.own h) (t.arc P) (t.span P h x T) := by
  induction n generalizing h P with
  | zero =>
    have := card_pos.mpr (show P.Nonempty from ⟨h,p.start⟩)
    omega
  | succ n ih =>
    rcases p.uncons a with ⟨eq,u⟩|⟨i,Q,v,si,m,nq,u⟩
    · subst x P
      rw [Wood.arc_one,Wood.span_one]
      exact Line.last (a.reach p.left)
    · subst P
      have fresh : t.own h ∉ t.arc Q := by
        intro g
        obtain ⟨j,hj,eq⟩ := mem_image.mp g
        exact nq ((p.inj a (mem_insert_of_mem hj) (mem_insert_self ..) eq) ▸ hj)
      rw [card_insert_of_notMem nq] at e
      rw [Wood.arc_more,t.span_cons m v.start v.finish nq]
      exact Line.down si (congrArg t.own m) fresh (ih v (by omega))

theorem line (T : Finset V) :
    Line t (t.own x) T (t.own h) (t.arc P) (t.span P h x T) :=
  p.line_aux a _ le_rfl T

theorem arm : Arm t x (t.own h) (t.arc P) (t.run P h x) := p.line a (t.last x)

end Trail
end LDMI
