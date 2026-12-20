import LDMI.Stage

/-! Top flowers and their descendants retain their identity during
a search. Grafting acts at the same indices. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r R : State V K W}
  {z : Site V} {x y i j k h a b u v g : V} {t T : Wood V}
  {d : Dual V W} {J P U : Finset V} {m : Menu V} {lt : V → V → Bool}
set_option linter.unusedSectionVars false

def Wood.high (t : Wood V) (d : Dual V W) (k : V) := ∃ h ∈ t.fwd, k ∈ d.bag h
instance (t : Wood V) (d : Dual V W) (k : V) : Decidable (t.high d k) := by
  unfold Wood.high; infer_instance
def Wood.score (t : Wood V) (d : Dual V W) (k : V) : ℤ :=
  if t.high d k then 1 else if k ∈ t.rev then -1 else -2

theorem Wood.score_range (t : Wood V) (d : Dual V W) (k : V) :
    -2 ≤ t.score d k ∧ t.score d k ≤ 1 := by unfold score; split_ifs <;> decide
theorem Wood.high_self (d : Dual V W) (hk : k ∈ t.fwd) : t.high d k :=
  ⟨k,hk,d.center k⟩
theorem Wood.best (hk : t.high d k) : t.score d k = 1 := if_pos hk

namespace Forest
variable (f : Forest I r z t)
include f

theorem top_high (hk : k ∈ z.top r) : t.high r.d k ↔ k ∈ t.fwd := by
  refine ⟨?_,Wood.high_self _⟩
  rintro ⟨h,fh,e⟩
  have l := f.label (Wood.mem_fwd.mp fh).1
  have g := (Dual.mem_bag.mp e).resolve_right (Site.mem_top.mp hk |>.2 _ l)
  rwa [g]

theorem rev_score (hk : k ∈ t.rev) : t.score r.d k = -1 := by
  have n := (f.top_high (f.seen (f.rev hk))).not.mpr (fun h => (Wood.mem_fwd.mp h).2 hk)
  rw [Wood.score,if_neg n,if_pos hk]

theorem top_score (hk : k ∈ z.top r) :
    t.score r.d k = if k ∈ t.fwd then 1 else if k ∈ t.rev then -1 else -2 := by
  simp only [Wood.score,f.top_high hk]

theorem outlet_top (hk : k ∈ z.top r) (hi : i ∈ r.d.bag k) (o : t.outlet r.d i) :
    k ∈ t.seen ∧ i ∈ t.exit r.d k := by
  have p := f.outlet_seen o
  have s : k ∈ t.seen := by
    by_contra n
    exact disjoint_left.mp (f.unseen hk n p.1) hi p.2
  have e := f.owner (t.seen_node s) (by rw [Wood.area_seen s]; exact hi)
  have v := o.2
  rw [e] at v; exact ⟨s,v⟩

theorem outlet_body (hk : k ∈ z.top r) (hi : i ∈ r.d.inside k) (o : t.outlet r.d i) :
    k ∈ t.fwd := by
  have e := (f.outlet_top hk (r.d.under _ hi) o).2
  by_contra n
  rw [Wood.exit,if_neg n,mem_singleton] at e
  exact f.lam.out _ (z.top_cut _ hk) (e ▸ hi)

theorem outlet_bud (hk : k ∈ z.top r) (o : t.outlet r.d k) : k ∈ t.rev := by
  obtain ⟨s,e⟩ := f.outlet_top hk (r.d.center k) o
  by_contra n
  rw [Wood.exit,if_pos (Wood.mem_fwd.mpr ⟨s,n⟩)] at e
  exact f.lam.out _ (f.cut s) e

theorem real_active (hk : k ∈ t.fwd) : ∃ i ∈ r.d.reals I.f k, i ∈ t.active ∧ i ∉ t.roots := by
  have s := (Wood.mem_fwd.mp hk).1
  obtain ⟨i,hi⟩ := (f.ready s).real
  obtain ⟨key,e⟩ := mem_inter.mp hi
  exact ⟨i,Dual.mem_reals.mpr ⟨e,(f.ready s).keys key⟩,
    f.active (t.seen_node s) (by rwa [Wood.bucket_fwd hk]),f.root_real e⟩

theorem rev_active (hk : k ∈ t.rev) : k ∈ t.active :=
  f.active (t.seen_node (f.rev hk))
    (by rw [Wood.bucket_single (fun e => (Wood.mem_fwd.mp e).2 hk)]; simp)

end Forest

namespace Bundle
variable (c : Bundle I r z t J U b x g m lt)
include c
local notation "w" => r.wrap I.f (z.sky r) U b x g
local notation "v0" => Extension.front J b x m lt
local notation "T0" => Extension.apply v0 t (State.d w)

theorem fresh_fwd : b ∈ (T0).fwd := c.attach.fwd.mpr (by simp [Extension.front])
theorem gain (hk : k ∈ z.top r) (e : k ∈ J) (hi : i ∈ r.d.bag k) :
    (T0).high (w).d i := by
  have sub := (c.seat.part _ (z.top_cut _ hk) (c.focus.no_sky (z.top_sub _ hk))).resolve_right
    (fun u0 => disjoint_left.mp u0 (r.d.center k) ((c.full _ hk).mpr e))
  exact ⟨b,c.fresh_fwd,(w).d.under _ ((c.iff_in (c.part_live (sub hi))).mpr (sub hi))⟩

theorem old_high (hi : t.high r.d i) : (T0).high (w).d i := by
  obtain ⟨h,fh,e⟩ := hi
  have top := c.forest.seen (Wood.mem_fwd.mp fh).1
  by_cases p : h ∈ J
  · exact c.gain top p e
  have n := c.lk (z.top_cut _ top)
  refine ⟨h,((v0).old_fwd n p).mpr fh,?_⟩
  rw [Dual.bag,(c.still (z.top_sub _ top)).inside]; exact e

end Bundle

namespace Stage
variable (p : Stage I z r t R T)
include p

theorem high (hi : t.high r.d i) : T.high R.d i := by
  cases p with
  | wrap c _ => exact c.old_high hi
  | @graft b x c e =>
    obtain ⟨h,fh,g⟩ := hi
    have n : h ≠ b := fun u0 => c.fresh (u0 ▸ (Wood.mem_fwd.mp fh).1)
    exact ⟨h,((t.awake b x b false).old_fwd n (notMem_empty _)).mpr fh,g⟩
  | @back b x g c _ =>
    obtain ⟨h,fh,j0⟩ := hi
    have n : h ≠ b := fun u0 => c.fresh (u0 ▸ (Wood.mem_fwd.mp fh).1)
    exact ⟨h,((t.awake b x g true).old_fwd n (notMem_empty _)).mpr fh,j0⟩

theorem new_high (hi : i ∈ z.labels R) (n : i ∉ z.labels r) : T.high R.d i := by
  cases p with
  | wrap c _ =>
    rw [c.labels] at hi
    rw [(mem_insert.mp hi).resolve_right n]
    exact Wood.high_self _ c.fresh_fwd
  | graft => exact False.elim (n (by cases z <;> exact hi))
  | back => exact False.elim (n hi)

theorem top (hk : k ∈ z.top r) :
    T.high R.d k ∨ k ∈ z.top R ∧ (Marked I r z k → Marked I R z k) := by
  cases p with
  | @wrap J _ _ _ _ _ _ c _ =>
    by_cases n : k ∈ J
    · exact Or.inl (c.gain hk n (r.d.center _))
    refine Or.inr ⟨?_,?_⟩
    · rw [c.top]; exact mem_insert_of_mem (mem_sdiff.mpr ⟨hk,(c.full k hk).not.mpr n⟩)
    rintro ⟨s,G,h⟩; exact ⟨s,G,c.enlarge.extend h⟩
  | @graft b x c e =>
    by_cases n : k = b
    · subst k; apply Or.inl
      apply Wood.high_self
      simp [Wood.fwd,Extension.apply,Wood.awake,c.fresh,show b ∉ t.rev from fun h => c.fresh (c.forest.rev h)]
    refine Or.inr ⟨by cases z <;> exact hk,?_⟩
    rintro ⟨s,G,h⟩
    exact ⟨s,G,h.graft (c.graft e) (z.top_sub _ c.top) n⟩
  | back => exact Or.inr ⟨hk,id⟩

end Stage

namespace Stages
variable (p : Stages I z r t R T)
include p

theorem new_high (hi : i ∈ z.labels R) (n : i ∉ z.labels r) : T.high R.d i := by
  induction p with
  | refl => contradiction
  | snoc _ q ih =>
    by_contra m
    exact m (q.new_high hi (fun u0 => m (q.high (ih u0))))

theorem top (hk : k ∈ z.top r) :
    T.high R.d k ∨ k ∈ z.top R ∧ (Marked I r z k → Marked I R z k) := by
  induction p with
  | refl => exact Or.inr ⟨hk,id⟩
  | snoc _ q ih =>
    rcases ih with e|⟨e,g⟩
    · exact .inl (q.high e)
    rcases q.top e with m|⟨m,u0⟩
    · exact .inl m
    exact .inr ⟨m,u0 ∘ g⟩

end Stages
end LDMI
