import LDMI.Peeling

/-! Monotonicity of the integer potential. Cut names in the intermediate
region refer to the old cuts that survived, even if the same storage
slot is later reused for a new one. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {z : Site V} {x y i j k h a b u v g : V} {t T : Wood V} {A B : Stop I z}
set_option linter.unusedSectionVars false

theorem Forest.high_down (f : Forest I r z t) (hk : t.high r.d k) (l : k ∈ z.labels r)
    (hi : i ∈ r.d.bag k) : t.high r.d i := by
  obtain ⟨h,fh,e⟩ := hk
  refine ⟨h,fh,?_⟩
  rcases Dual.mem_bag.mp e with eq|e
  · rwa [← eq]
  exact r.d.under _ (f.lam.pack (f.cut (Wood.mem_fwd.mp fh).1) (z.label_sub r l) e hi)

namespace Stop
variable (D : Stop I z)

def score (k : V) := D.t.score D.r.d k
def potential := ∑ k ∈ z.labels D.r, D.score k
theorem best (hk : D.t.high D.r.d k) : D.score k = 1 := Wood.best hk
theorem bounds (k : V) : -2 ≤ D.score k ∧ D.score k ≤ 1 := Wood.score_range ..
theorem top_score (hk : k ∈ z.top D.r) :
    D.score k = if k ∈ D.t.fwd then 1 else if k ∈ D.t.rev then -1 else -2 :=
  D.halt.top_score hk

@[simp] theorem labels_next : z.labels D.next = z.labels D.r := by simp [next]
@[simp] theorem top_next : z.top D.next = z.top D.r := by simp [next]
theorem active_mark (hi : i ∈ D.t.active) (nr : i ∉ D.t.roots) : Marked I D.next z i :=
  ((D.halt.marked hi nr).move D.halt.toForest D.w).2

theorem high_act (hk : k ∈ D.t.fwd) :
    ∃ i ∈ D.r.d.reals I.f k, Marked I D.next z i := by
  obtain ⟨i,hi,g,n⟩ := D.halt.real_active hk
  exact ⟨i,hi,D.active_mark g n⟩

theorem location (m : Marked I D.r z i) : D.t.outlet D.r.d i :=
  (m.move D.halt.toForest D.w).1

end Stop

structure Passage (A B : Stop I z) (r : State V K W) (t : Wood V) : Prop where
  peel : Peeling I z A.next r
  search : Stages I z r t B.r B.t

namespace Passage
variable (p : Passage A B r t)
include p

theorem left : z.labels r ⊆ z.labels A.r := A.labels_next ▸ p.peel.labels
theorem right : z.labels r ⊆ z.labels B.r := p.search.labels

theorem inside (hk : k ∈ z.labels r) : B.r.d.inside k = A.r.d.inside k :=
  (p.search.stays hk).trans (p.peel.inside hk)

theorem survives (hk : k ∈ A.t.fwd) : k ∈ z.labels r :=
  p.peel.survive (by rw [A.labels_next]; exact A.halt.label (Wood.mem_fwd.mp hk).1)
    (A.halt.forward_up A.w hk)

theorem high (l : k ∈ z.labels A.r) (hk : A.t.high A.r.d k) : k ∈ z.labels r := by
  obtain ⟨h,fh,e⟩ := hk
  exact p.peel.down (p.survives fh) (by rwa [A.labels_next]) e

theorem forward (hk : k ∈ A.t.fwd) : B.t.high B.r.d k := by
  have h := p.survives hk
  have u0 : k ∈ z.top r :=
    p.peel.top (by rw [A.top_next]; exact A.halt.seen (Wood.mem_fwd.mp hk).1) h
  rcases p.search.top u0 with m|⟨m,_⟩
  · exact m
  obtain ⟨i,hi,e⟩ := A.high_act hk
  have y := (Dual.mem_reals.mp hi).1
  have loc := B.location (p.search.real_mark y (p.peel.marked (p.peel.after.real_live y) e))
  exact (B.halt.top_high m).mpr
    (B.halt.outlet_body m (by rw [p.inside h]; exact (Dual.mem_reals.mp hi).2) loc)

theorem inherit_high (_l : k ∈ z.labels A.r) (hk : A.t.high A.r.d k) : B.t.high B.r.d k := by
  obtain ⟨h,fh,e⟩ := hk
  have keep := p.survives fh
  apply B.halt.high_down (p.forward fh) (p.right keep)
  rw [Dual.bag,p.inside keep]; exact e

theorem reverse (hk : k ∈ A.t.rev) (l : k ∈ z.labels r) : -1 ≤ B.score k := by
  have top := A.halt.seen (A.halt.rev hk)
  have u := p.peel.top (by rwa [A.top_next]) l
  rcases p.search.top u with g|⟨g,q⟩
  · rw [B.best g]; decide
  have m := A.active_mark (A.halt.rev_active hk) (A.halt.no_root (A.halt.rev hk))
  have n := p.peel.marked (p.peel.after.bud_live (z.label_sub r l)) m
  have b0 := B.halt.outlet_bud g (B.location (q n))
  exact (B.halt.rev_score b0).ge

theorem mono (l : k ∈ z.labels r) : A.score k ≤ B.score k := by
  by_cases g : A.t.high A.r.d k
  · rw [A.best g,B.best (p.inherit_high (p.left l) g)]
  rw [Stop.score,Wood.score,if_neg g]
  split
  · rename_i h; exact p.reverse h l
  exact (B.bounds k).1

theorem disappeared (l : k ∈ z.labels A.r) (n : k ∉ z.labels r) : A.score k < 0 := by
  have g : ¬A.t.high A.r.d k := fun e => n (p.high l e)
  rw [Stop.score,Wood.score,if_neg g]; split <;> decide

theorem born (l : k ∈ z.labels B.r) (n : k ∉ z.labels r) : 0 < B.score k := by
  rw [B.best (p.search.new_high l n)]; decide

end Passage

end LDMI
