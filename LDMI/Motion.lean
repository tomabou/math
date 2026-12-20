import LDMI.Merge

/-! Dual motion at an exhausted forest. The values of the motion are
given by constant-time point queries on the forest and the cut masks. -/

open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h a b u v : V} {t : Wood V} {d : Dual V W}
  {J L R P Q T : Finset V} {δ : W}
set_option linter.unusedSectionVars false

namespace Wood
variable (t) (d)

def visited (i : V) := t.own i ∈ t.nodes ∧ i ∈ t.area d (t.own i)
def outlet (i : V) := t.own i ∈ t.nodes ∧ i ∈ t.exit d (t.own i)

instance (i : V) : Decidable (t.visited d i) := by unfold visited; infer_instance
instance (i : V) : Decidable (t.outlet d i) := by unfold outlet; infer_instance

def swing (δ : W) (k : V) : W :=
  if k ∈ t.seen then (if k ∈ t.rev then -δ else δ) else 0
def deltaA (δ : W) (i : V) : W := t.swing δ i - if i ∈ t.roots then δ else 0
def due (δ : W) (i : V) : W := if i ∈ d.inside (t.own i) then t.swing δ (t.own i) else 0
def drift (δ : W) (i : V) : W :=
  if t.outlet d i then -δ else if t.visited d i then δ else 0

end Wood

def Dual.rate (d : Dual V W) (J : Finset V) (i : V) : W :=
  d.a i - ∑ h ∈ J, if i ∈ d.inside h then d.q h else 0

def State.move (r : State V K W) (z : Site V) (t : Wood V) (δ : W) : State V K W :=
  {r with d := {r.d with
      a := fun i => r.d.a i + t.deltaA δ i
      q := fun k => r.d.q k + (t.swing δ k - if z = .inner k then δ else 0)}}

namespace Forest
variable (a0 : Forest I r z t)
include a0

theorem visited (hk : k ∈ t.nodes) (hi : i ∈ t.area r.d k) : t.visited r.d i := by
  rw [Wood.visited,a0.owner hk hi]; exact ⟨hk,hi⟩
theorem visited_room (hi : t.visited r.d i) : i ∈ z.room r I.f := a0.node_in hi.1 hi.2
theorem outlet_seen (hi : t.outlet r.d i) : t.visited r.d i :=
  ⟨hi.1,t.exit_in _ _ hi.2⟩
theorem outlet_act (hi : i ∈ t.active) : t.outlet r.d i := ⟨a0.reach hi,a0.at_exit hi⟩

theorem core_bud (hk : k ∈ r.d.cuts) : k ∈ I.f.core r.d.cuts :=
  mem_union_right _ (I.f.aux_bud hk)

theorem root_real (hi : i ∈ I.f.real) : i ∉ t.roots := by
  intro u0
  rw [a0.roots_eq] at u0
  exact disjoint_left.mp a0.split u0
    (mem_union_left _ (a0.real_in hi (a0.toFocus.roots u0)))

theorem bud_not_root (hk : k ∈ r.d.cuts) : k ∉ t.roots := by
  rw [a0.roots_eq]
  cases z with
  | all => exact disjoint_left.mp a0.toOrdinary.disjoint (a0.core_bud hk)
  | inner h =>
    have e : h ∈ r.d.cuts := a0.opened
    simp only [Site.roots_inner,mem_singleton]
    intro m
    exact a0.lam.ok.tag (a0.lam.bank e) (m ▸ a0.lam.bank hk)

theorem tip_root (hk : k ∈ r.d.cuts) : I.f.mate k ∈ t.roots ↔ z = .inner k := by
  rw [a0.roots_eq]
  cases z with
  | all =>
    have n := disjoint_left.mp a0.toOrdinary.disjoint (mem_union_right _ (I.f.aux_tip hk))
    simp [n]
  | inner h =>
    simp only [Site.roots_inner,mem_singleton,Site.inner.injEq]
    exact a0.lam.ok.inv.injective.eq_iff.trans eq_comm

theorem proper (hk : k ∈ z.labels r) : z ≠ .inner k := by
  intro e
  subst z
  exact a0.lam.out k (Dual.mem_below.mp hk).1 (Dual.mem_below.mp hk).2

theorem no_delta (hi : i ∈ I.f.real) (δ : W) : t.deltaA δ i = 0 := by
  have n : i ∉ t.seen := fun e => a0.lam.not_real (a0.cut e) hi
  simp [Wood.deltaA,Wood.swing,n,a0.root_real hi]

theorem balanced (δ : W) : Balanced I (r.move z t δ) := by
  constructor
  · intro i hi
    change r.d.a i + t.deltaA δ i + (r.d.a (I.f.mate i) + t.deltaA δ (I.f.mate i)) = _
    rw [a0.no_delta hi,a0.no_delta (a0.lam.ok.paired.mem hi),add_zero,add_zero]
    exact a0.bal.pair i hi
  intro k hk
  change k ∈ r.d.cuts at hk
  have n : I.f.mate k ∉ t.seen :=
    fun e => a0.lam.ok.tag (a0.lam.bank hk) (a0.lam.bank (a0.cut e))
  have u0 : t.swing δ (I.f.mate k) = 0 := by rw [Wood.swing,if_neg n]
  change r.d.a k + t.deltaA δ k + (r.d.a (I.f.mate k) + t.deltaA δ (I.f.mate k)) = r.d.q k + _
  simp only [Wood.deltaA,u0,if_neg (a0.bud_not_root hk),a0.tip_root hk,← a0.bal.bud k hk]
  ring

theorem inside_area (hk : k ∈ t.seen) (hi : i ∈ r.d.inside k) : i ∈ t.area r.d k := by
  rw [Wood.area_seen hk]; exact r.d.under k hi
theorem body_own (hk : k ∈ t.seen) (hi : i ∈ r.d.inside k) : t.own i = k :=
  a0.owner (t.seen_node hk) (a0.inside_area hk hi)
theorem in_shift (hk : k ∈ t.seen) (hi : i ∈ r.d.inside k) (δ : W) :
    t.deltaA δ i = 0 := by
  have n : i ∉ t.seen := fun u0 => (Site.mem_top.mp (a0.seen u0)).2 _ (a0.label hk) hi
  have g : i ∉ t.roots := by
    rw [a0.roots_eq]; exact fun g => a0.toFocus.no_root (a0.label hk) g (r.d.under _ hi)
  simp [Wood.deltaA,Wood.swing,n,g]

theorem idle_delta (hi : ¬t.visited r.d i) (δ : W) :
    t.deltaA δ i = 0 ∧ t.due r.d δ i = 0 := by
  have n : i ∉ t.nodes := fun e => hi (a0.visited e (t.center ..))
  have ns : i ∉ t.seen := fun e => n (t.seen_node e)
  have nr : i ∉ t.roots := fun e => n (t.root_node e)
  refine ⟨by simp [Wood.deltaA,Wood.swing,ns,nr],?_⟩
  unfold Wood.due Wood.swing
  split
  · rename_i he
    rw [if_neg (show t.own i ∉ t.seen from fun g =>
      hi (a0.visited (t.seen_node g) (a0.inside_area g he)))]
  rfl

theorem drift_eq (δ : W) (i : V) :
    t.deltaA δ i - t.due r.d δ i = t.drift r.d δ i := by
  by_cases g : t.visited r.d i
  · have h := g.1
    have u0 := g.2
    simp only [Wood.drift,if_pos g,Wood.outlet,h,true_and]
    by_cases s : t.own i ∈ t.seen
    · rw [Wood.area_seen s,Dual.mem_bag] at u0
      rcases u0 with eq|he
      · have si : i ∈ t.seen := by rwa [eq]
        have ni := a0.lam.out i (a0.cut si)
        rw [← eq,Wood.deltaA,if_neg (a0.no_root si),Wood.due,← eq,if_neg ni,Wood.swing,if_pos si,
          Wood.exit]
        by_cases hv : i ∈ t.rev <;> simp [hv,Wood.fwd,si,ni]
      have n : i ≠ t.own i := fun e => a0.lam.out _ (a0.cut s) (by rw [← e] at he ⊢; exact he)
      rw [a0.in_shift s he,Wood.due,if_pos he,Wood.swing,if_pos s,Wood.exit]
      by_cases hv : t.own i ∈ t.rev <;> simp [hv,Wood.fwd,s,he,n]
    have rt := a0.as_root h s
    have eq := mem_singleton.mp (show i ∈ {t.own i} by rwa [Wood.area_root s] at u0)
    have ri : i ∈ t.roots := eq.symm ▸ rt
    have si := a0.root_free ri
    rw [← eq,Wood.deltaA,Wood.due,Wood.swing,if_neg si,if_pos ri,Wood.exit]
    simp [Wood.swing,si,s,Wood.fwd]
  obtain ⟨p,q⟩ := a0.idle_delta g δ
  have n : ¬t.outlet r.d i := fun e => g (a0.outlet_seen e)
  simp [Wood.drift,g,n,p,q]

theorem due_eq (_sub : J ⊆ r.d.cuts) (all : t.seen ⊆ J) (δ : W) (i : V) :
    (∑ k ∈ J, if i ∈ r.d.inside k then t.swing δ k else 0) = t.due r.d δ i := by
  unfold Wood.due
  apply sum_eq_single (t.own i)
  · intro k _ n
    by_cases s : k ∈ t.seen
    · exact if_neg (fun he => n (a0.body_own s he).symm)
    simp [Wood.swing,s]
  intro n
  have u : t.own i ∉ t.seen := fun e => n (all e)
  simp [Wood.swing,u]

theorem rate_move (δ : W) (i : V) : (r.move z t δ).d.rate (z.labels r) i =
    r.d.rate (z.labels r) i + t.drift r.d δ i := by
  have e : (∑ k ∈ z.labels r, if i ∈ r.d.inside k then (r.move z t δ).d.q k else 0) =
      (∑ k ∈ z.labels r, if i ∈ r.d.inside k then r.d.q k else 0) + t.due r.d δ i := by
    rw [← a0.due_eq (z.label_sub r) (fun _ => a0.label) δ i,← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    simp only [State.move,if_neg (a0.proper hk),sub_zero]
    split <;> simp
  simp only [Dual.rate,show (r.move z t δ).d.inside = r.d.inside from rfl,e]
  change r.d.a i + t.deltaA δ i - _ = _
  rw [← a0.drift_eq]; ring

end Forest
end LDMI
