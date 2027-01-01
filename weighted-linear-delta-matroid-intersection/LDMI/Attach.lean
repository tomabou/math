import LDMI.Forest

/-! Growth and contraction use one forest update. Newly active points
are appended. A retained child's parent may lie in the contracted region. -/

open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] {i j b h k x y : V}
  {S T J : Finset V} {lt rt : V → V → Bool} {d : Dual V W}
  {t : Wood V}
set_option linter.unusedSectionVars false

structure Later (S : Finset V) (lt : V → V → Bool) (T : Finset V) (rt : V → V → Bool) : Prop where
  ord : Ordered (S ∪ T) rt
  old : ∀ i ∈ S, ∀ j ∈ S, rt i j = lt i j
  last : ∀ i ∈ S, ∀ j ∈ T, j ∉ S → rt i j

theorem Later.before (a : Later S lt T rt) (hi : i ∈ S ∪ T) (hj : j ∈ S) (e : rt i j) :
    i ∈ S ∧ lt i j := by
  have ni : i ∈ S := by
    by_contra n
    exact a.ord.asymm hi (mem_union_left _ hj) e
      (a.last j hj i ((mem_union.mp hi).resolve_left n) n)
  exact ⟨ni,by rwa [← a.old _ ni _ hj]⟩

def appendOrder (S : Finset V) (lt rt : V → V → Bool) (i j : V) : Bool :=
  if i ∈ S then if j ∈ S then lt i j else true
  else if j ∈ S then false else rt i j

theorem Ordered.append (a : Ordered S lt) (c : Ordered T rt) : Later S lt T (appendOrder S lt rt) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro i hi j hj ne
    by_cases u : i ∈ S <;> by_cases v : j ∈ S <;> simp [appendOrder,u,v]
    · exact a.trich i u j v ne
    exact c.trich i ((mem_union.mp hi).resolve_left u) j ((mem_union.mp hj).resolve_left v) ne
  · intro i hi
    by_cases u : i ∈ S
    · simp [appendOrder,u,a.irrefl _ u]
    simp [appendOrder,u,c.irrefl _ ((mem_union.mp hi).resolve_left u)]
  · intro i hi j hj k hk
    by_cases u : i ∈ S <;> by_cases v : j ∈ S <;> by_cases w : k ∈ S <;>
      simp [appendOrder,u,v,w]
    · exact a.trans _ u _ v _ w
    exact c.trans _ ((mem_union.mp hi).resolve_left u) _ ((mem_union.mp hj).resolve_left v)
      _ ((mem_union.mp hk).resolve_left w)
  · intro i hi j hj; simp [appendOrder,hi,hj]
  · intro i hi j _ nj; simp [appendOrder,hi,nj]

structure Extension (V : Type*) where
  lost : Finset V
  bud : V
  rev : Bool
  parent : V
  entry : V
  menu : Menu V
  lt : V → V → Bool

namespace Extension

variable (e : Extension V)
def output := if e.rev then Menu.point e.bud else e.menu
def input := if e.rev then e.menu else Menu.point e.bud
def exit (d : Dual V W) := if e.rev then {e.bud} else d.inside e.bud

def apply (t : Wood V) (d : Dual V W) : Wood V where
  guide := Function.update t.guide e.bud e.menu
  roots := t.roots
  seen := insert e.bud (t.seen \ e.lost)
  rev := if e.rev then insert e.bud (t.rev \ e.lost) else t.rev \ e.lost
  par := Function.update t.par e.bud e.parent
  ent := Function.update t.ent e.bud e.entry
  own := fun i => if i ∈ d.bag e.bud then e.bud else t.own i
  active := t.active ∪ e.output.keys
  lt := e.lt

@[simp] theorem seen : e.bud ∈ (e.apply t d).seen := mem_insert_self ..
@[simp] theorem active : (e.apply t d).active = t.active ∪ e.output.keys := rfl
@[simp] theorem par : (e.apply t d).par e.bud = e.parent := Function.update_self ..
@[simp] theorem ent : (e.apply t d).ent e.bud = e.entry := Function.update_self ..
theorem olds : t.active ⊆ (e.apply t d).active := subset_union_left
theorem prior (ne : k ≠ e.bud) : k ∈ (e.apply t d).seen ↔ k ∈ t.seen ∧ k ∉ e.lost := by
  simp [apply,ne]
theorem back (ne : k ≠ e.bud) : k ∈ (e.apply t d).rev ↔ k ∈ t.rev ∧ k ∉ e.lost := by
  unfold apply; dsimp; split <;> simp [ne]
theorem old_fwd (ne : k ≠ e.bud) (nk : k ∉ e.lost) :
    k ∈ (e.apply t d).fwd ↔ k ∈ t.fwd := by
  simp [e.prior ne,e.back ne,nk]

end Extension

variable {e : Extension V} [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r s : State V K W}
  {z : Site V}

structure Attach (I : Problem V K W) (r s : State V K W) (z : Site V) (t : Wood V)
    (e : Extension V) : Prop where
  base : Forest I r z t
  next : Focus I s z
  space : Space I s z
  equip : Equipped I.f s (e.apply t s.d).guide (z.labels s)
  roots : z.roots s I.f = z.roots r I.f
  lost : e.lost ⊆ t.seen
  new : e.bud ∉ t.nodes
  top : z.top s = insert e.bud (z.top r \ e.lost)
  pos : e.rev → 0 < s.d.q e.bud
  price : ∀ k ∈ z.top r, k ≠ e.bud → k ∉ e.lost → s.d.q k = r.d.q k
  inside : ∀ k ∈ t.seen, k ∉ e.lost → s.d.inside k = r.d.inside k
  tight : ∀ k ∈ t.seen, k ∉ e.lost → ∀ i ∈ t.active, ∀ j ∈ r.d.bag k,
    s.d.Tight s.A i j ↔ r.d.Tight r.A i j
  take : ∀ k ∈ e.lost, r.d.bag k ⊆ s.d.bag e.bud
  retain : ∀ i ∈ t.active, i ∈ s.d.bag e.bud → i ∈ e.output.keys
  later : Later t.active t.lt e.output.keys e.lt
  order : ∀ i ∈ e.output.keys, ∀ j ∈ e.output.keys, e.lt i j = e.output.lt i j

namespace Attach
variable (a : Attach I r s z t e)
include a
local notation "v" => e.apply t s.d

theorem fresh : e.bud ∉ t.seen := fun h => a.new (t.seen_node h)
theorem fresh_rev : e.bud ∉ t.rev := fun h => a.fresh (a.base.rev h)

theorem dir : e.bud ∈ (v).rev ↔ e.rev := by
  have n := a.fresh_rev
  unfold Extension.apply; dsimp; split <;> simp_all

theorem fwd : e.bud ∈ (v).fwd ↔ ¬ e.rev := by simp [a.dir]

theorem output : (v).output e.bud = e.output := by
  simp only [Wood.output,a.fwd]
  cases m : e.rev <;> simp [Extension.output,Extension.apply,m]
theorem input : (v).input e.bud = e.input := by
  simp only [Wood.input,a.dir]
  unfold Extension.input
  split <;> simp [Extension.apply]
theorem exit : (v).exit s.d e.bud = e.exit s.d := by
  simp only [Wood.exit,a.fwd]
  cases m : e.rev <;> simp [Extension.exit,m]

theorem seen : (v).seen ⊆ z.top s := by
  rw [a.top]
  exact insert_subset_insert _ (sdiff_subset_sdiff a.base.seen (Subset.refl _))

theorem rev : (v).rev ⊆ (v).seen := by
  have h := sdiff_subset_sdiff a.base.rev (Subset.refl e.lost)
  unfold Extension.apply; dsimp; split
  · exact insert_subset_insert _ h
  exact h.trans (subset_insert ..)

theorem positive (hk : k ∈ z.top s) (nk : k ∉ (v).fwd) : 0 < s.d.q k := by
  rw [a.top,mem_insert,mem_sdiff] at hk
  rcases hk with eq|⟨hk,kn⟩
  · subst k; exact a.pos (not_not.mp (a.fwd.not.mp nk))
  by_cases m : k = e.bud
  · subst k; exact a.pos (not_not.mp (a.fwd.not.mp nk))
  rw [a.price _ hk m kn]
  exact a.base.positive _ hk ((e.old_fwd m kn).not.mp nk)

theorem ready : Ready I.f s.d s.A (s.live I.f) e.bud e.menu := by
  have m := a.equip _ (z.top_sub _ (a.seen e.seen))
  simpa [Extension.apply] using m

theorem keys : e.output.keys ⊆ s.d.bag e.bud := by
  unfold Extension.output
  split
  · exact singleton_subset_iff.mpr (s.d.center _)
  exact a.ready.keys.trans (s.d.under _)

theorem loc_new : Located v s.d e.bud := by
  refine ⟨?_,?_,?_⟩
  · rw [Wood.area_seen e.seen]
    intro i hi; exact if_pos hi
  · rw [Wood.area_seen e.seen,Wood.bucket,a.output]
    intro i hi
    rw [Extension.active,mem_union]
    exact or_iff_right_of_imp (fun h => a.retain i h hi)
  · rw [Wood.bucket,a.output]
    exact a.order

theorem ret (hk : k ∈ (v).nodes) (ne : k ≠ e.bud) : k ∈ t.nodes ∧ k ∉ e.lost := by
  rcases Wood.mem_nodes.mp hk with h|h
  · exact ⟨t.root_node h,fun n => a.base.no_root (a.lost n) h⟩
  · have m := (e.prior ne).mp h
    exact ⟨t.seen_node m.1,m.2⟩

theorem retained (hk : k ∈ t.nodes) (n : k ∉ e.lost) : k ∈ (v).nodes := by
  rcases Wood.mem_nodes.mp hk with h|h
  · exact (v).root_node h
  exact (v).seen_node (mem_insert_of_mem (mem_sdiff.mpr ⟨h,n⟩))

theorem old_area (hk : k ∈ (v).nodes) (ne : k ≠ e.bud) :
    (v).area s.d k = t.area r.d k := by
  have n := (a.ret hk ne).2
  by_cases h : k ∈ t.seen
  · rw [Wood.area_seen ((e.prior ne).mpr ⟨h,n⟩),Wood.area_seen h]
    unfold Dual.bag; rw [a.inside k h n]
  · rw [Wood.area_root (fun m => h ((e.prior ne).mp m).1),Wood.area_root h]

theorem old_output (ne : k ≠ e.bud) (n : k ∉ e.lost) :
    (v).output k = t.output k := by
  have m : (v).guide k = t.guide k := Function.update_of_ne ne ..
  simp only [Wood.output,e.old_fwd ne n,m]

theorem old_input (ne : k ≠ e.bud) (n : k ∉ e.lost) :
    (v).input k = t.input k := by
  have m : (v).guide k = t.guide k := Function.update_of_ne ne ..
  simp only [Wood.input,e.back ne,n,not_false_eq_true,and_true,m]

theorem old_exit (hk : k ∈ (v).seen) (ne : k ≠ e.bud) :
    (v).exit s.d k = t.exit r.d k := by
  obtain ⟨h,n⟩ := (e.prior ne).mp hk
  simp only [Wood.exit,e.old_fwd ne n,a.inside k h n]

theorem sep (hk : k ∈ (v).nodes) (ne : k ≠ e.bud) :
    Disjoint (t.area r.d k) (s.d.bag e.bud) := by
  rw [← a.old_area hk ne]
  by_cases m : k ∈ (v).seen
  · rw [Wood.area_seen m]; exact a.next.top_disj (a.seen m) (a.seen e.seen) ne
  have hr : k ∈ t.roots := (Wood.mem_nodes.mp hk).resolve_right m
  rw [a.base.roots_eq,← a.roots] at hr
  rw [Wood.area_root m,disjoint_singleton_left]
  exact a.next.no_root (z.top_sub _ (a.seen e.seen)) hr

theorem loc (hk : k ∈ (v).nodes) : Located v s.d k := by
  by_cases ne : k = e.bud
  · subst k; exact a.loc_new
  obtain ⟨old,nk⟩ := a.ret hk ne
  have m := a.base.loc _ old
  have key : (v).bucket k = t.bucket k := by rw [Wood.bucket,a.old_output ne nk]; rfl
  have n := a.sep hk ne
  refine ⟨?_,?_,?_⟩
  · rw [a.old_area hk ne]
    intro i hi
    exact (if_neg (disjoint_left.mp n hi)).trans (m.own i hi)
  · rw [a.old_area hk ne,key,Extension.active]
    intro i hi
    rw [mem_union,m.keys _ hi,or_iff_left]
    exact fun h => disjoint_left.mp n hi (a.keys h)
  · rw [key,a.old_output ne nk]
    intro i hi j hj
    exact (a.later.old _ (a.base.active old hi) _ (a.base.active old hj)).trans (m.order _ hi _ hj)

theorem act (hi : i ∈ (v).active) : (v).own i ∈ (v).nodes ∧ i ∈ (v).area s.d ((v).own i) := by
  by_cases m : i ∈ s.d.bag e.bud
  · have h : (v).own i = e.bud := if_pos m
    rw [h,Wood.area_seen e.seen]; exact ⟨(v).seen_node e.seen,m⟩
  have old := (mem_union.mp hi).resolve_right (fun h => m (a.keys h))
  obtain ⟨k,n⟩ := a.base.act i old
  have nk : t.own i ∉ e.lost := by
    intro h
    rw [Wood.area_seen (a.lost h)] at n
    exact m (a.take _ h n)
  have ne : t.own i ≠ e.bud := fun eh => a.new (eh ▸ k)
  have u : (v).own i = t.own i := if_neg m
  rw [u,a.old_area (a.retained k nk) ne]
  exact ⟨a.retained k nk,n⟩

theorem parent_old (hk : k ∈ (v).seen) (ne : k ≠ e.bud) :
    Parent v s.d s.A k := by
  obtain ⟨h,n⟩ := (e.prior ne).mp hk
  have node := (v).seen_node hk
  have ok := t.seen_node h
  have p := a.base.parent k h
  have l : (v).par k = t.par k := Function.update_of_ne ne ..
  have u : (v).ent k = t.ent k := Function.update_of_ne ne ..
  have m : (v).bucket k = t.bucket k := by rw [Wood.bucket,a.old_output ne n]; rfl
  have g : (v).inlet k = t.inlet k := by rw [Wood.inlet,a.old_input ne n]; rfl
  have tight : ∀ i ∈ t.active, ∀ j ∈ t.area r.d k, s.d.Tight s.A i j ↔ r.d.Tight r.A i j := by
    rw [Wood.area_seen h]
    exact a.tight k h n
  have f := tight _ p.act
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [l]; exact e.olds p.act
  · rw [g,u]; exact p.entry
  · rw [l,u]; exact (f _ (a.base.inlet_in h p.entry)).mpr p.edge
  · rw [l,m]
    intro i hi
    exact (a.later.old _ p.act _ (a.base.active ok hi)).trans (p.before i hi)
  · rw [g,l,a.old_input ne n,u]
    intro i hi edge
    exact p.first i hi ((f _ (a.base.inlet_in h hi)).mp edge)
  · rw [a.old_exit hk ne,l]
    intro i hi edge
    exact p.noexit i hi ((f _ (t.exit_in _ _ hi)).mp edge)
  · rw [l,a.old_area node ne]
    intro i hi he j hj edge
    obtain ⟨old,m⟩ := a.later.before hi p.act he
    exact p.earlier i old m j hj ((tight _ old _ hj).mp edge)

theorem done (p : Parent v s.d s.A e.bud) : Forest I s z v := by
  refine ⟨a.next,a.space,a.equip,a.base.roots_eq.trans a.roots.symm,a.seen,a.rev,
    fun _ => a.positive,fun _ => a.loc,fun _ => a.act,a.later.ord,?_⟩
  intro k hk
  by_cases m : k = e.bud
  · subst k; exact p
  exact a.parent_old hk m

theorem build (pa : e.parent ∈ t.active)
    (en : e.entry ∈ e.input.keys)
    (edge : s.d.Tight s.A e.parent e.entry)
    (before : ∀ i ∈ e.output.keys, i ∈ t.active → t.lt e.parent i)
    (first : ∀ i ∈ e.input.keys, s.d.Tight s.A e.parent i → ¬e.input.lt i e.entry)
    (noexit : ∀ i ∈ e.exit s.d, ¬s.d.Tight s.A e.parent i)
    (earlier : ∀ y ∈ t.active, t.lt y e.parent → ∀ i ∈ s.d.bag e.bud, ¬s.d.Tight s.A y i) :
    Forest I s z v := by
  apply a.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [e.par]; exact e.olds pa
  · rw [Wood.inlet,a.input,e.ent]; exact en
  · rw [e.par,e.ent]; exact edge
  · rw [e.par,Wood.bucket,a.output]
    intro i hi
    by_cases h : i ∈ t.active
    · exact (a.later.old _ pa _ h).trans (before i hi h)
    exact a.later.last _ pa i hi h
  · rw [Wood.inlet,a.input,e.par,e.ent]; exact first
  · rw [a.exit,e.par]; exact noexit
  · rw [e.par,Wood.area_seen e.seen]
    intro i hi he
    obtain ⟨m,n⟩ := a.later.before hi pa he
    exact earlier i m n

end Attach
end LDMI
