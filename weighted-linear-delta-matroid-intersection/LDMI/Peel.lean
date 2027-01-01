import LDMI.Line

/-! Forcing one parent edge and the two adjacent pieces. A protected
remainder has no tight neighbor at or before the current parent. -/

open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j g k h l p : V} {t : Wood V} {m : V → V}
  {J P Q S L R T U : Finset V}
set_option linter.unusedSectionVars false

def Fenced (r : State V K W) (t : Wood V) (p : V) (P : Finset V) :=
  ∀ y ∈ t.active, ∀ i ∈ P, r.d.Tight r.A y i → t.lt p y

theorem Fenced.sub (a : Fenced r t p P) (sub : Q ⊆ P) : Fenced r t p Q :=
  fun _ hy _ hi => a _ hy _ (sub hi)

namespace Forest
variable (a : Forest I r z t)
include a

theorem earlier_fence (hk : k ∈ t.seen) (hp : p ∈ t.active) (e : t.lt p (t.par k)) :
    Fenced r t p (t.area r.d k) := by
  intro y hy i hi tight
  by_cases h : y = t.par k
  · subst y; exact e
  have u := (a.parent _ hk).act
  exact a.ord.trans _ hp _ u _ hy e
    ((a.ord.trich _ hy _ u h).resolve_left (a.early_no hk hy hi tight))

theorem step_seal (hk : k ∈ t.seen) (e : t.own (t.par k) = h)
    (ap : Apart r.d (z.labels r) (t.stepSet h k) R)
    (sub : R ⊆ r.live I.f) (dh : Disjoint (t.area r.d h) R)
    (dk : Disjoint (t.enter r.d k) R) (quiet : ∀ y ∈ t.bucket h, ∀ i ∈ R, r.d.Tight r.A y i → t.lt (t.par k) y)
    (low : ∀ y ∈ t.takeOut h (t.par k), y ∈ L → y ∈ t.bucket h ∧ t.lt (t.par k) y) :
    Seal r.d r.A (z.labels r) (t.stepSet h k) R L := by
  have nh := a.par_node hk e
  have key := a.par_key hk e
  have nhk : h ≠ k := by rintro rfl; exact a.par_out hk (a.bucket_in nh key)
  have sk := t.seen_node hk
  have nd := a.disjoint nh sk nhk
  have p := a.parent _ hk
  have os := (a.out_sub nh key).trans (t.exit_in ..)
  have bs := a.base_area hk
  have no : t.par k ∉ L := fun g => a.ord.irrefl _ p.act ((low _ (a.out_firm nh key).mem g).2)
  apply Seal.pair a.alt (a.out_firm nh key) (a.base_firm hk) (a.step hk e) ap p.edge
  · intro n hn y hy
    have yy := ports_subset hy
    have q := os yy
    have showKey : y ∈ t.bucket h ∧ ¬t.lt y (t.par k) := by
      by_cases z0 : y ∈ L
      · obtain ⟨ky,u⟩ := low _ yy z0
        exact ⟨ky,a.ord.asymm p.act (a.active nh ky) u⟩
      obtain ⟨m,b,_,w⟩ := hn.escapes
        (show t.takeOut h (t.par k) ⊆ t.takeOut h (t.par k) ∪ t.base k ∪ R by grind) hy z0
      have target : n y ∈ t.base k ∨ n y ∈ R := by grind
      have outside : n y ∉ t.area r.d h := target.elim
        (fun g => disjoint_right.mp nd (bs g)) (disjoint_right.mp dh ·)
      have ly := target.elim (fun g => a.live sk (bs g)) (fun g => sub g)
      have ky := a.out_key nh (a.out_sub nh key yy) ly outside w.1
      have ay := a.active nh ky
      refine ⟨ky,?_⟩
      rcases target with m|m
      · exact a.early_no hk ay (bs m) w
      exact a.ord.asymm p.act ay (quiet _ ky _ m w)
    rw [Menu.mem_suffix,← (a.loc _ nh).order _ showKey.1 _ key]
    exact showKey
  · intro n hn hy
    obtain ⟨m,b,v,w⟩ := hn.escapes
      (show t.takeOut h (t.par k) ⊆ t.takeOut h (t.par k) ∪ t.base k ∪ R by grind) hy no
    have v0 : n (t.par k) ∉ R :=
      fun he => a.ord.irrefl _ p.act (quiet _ key _ he w)
    have v1 : n (t.par k) ∈ t.base k := by grind
    have cut : t.base k = (t.takeOut h (t.par k) ∪ t.base k ∪ R) ∩ t.enter r.d k := by
      have u := a.base_sub hk
      have v := Wood.enter_in hk r.d
      grind
    have esc : n (t.par k) ∈ ports (t.base k) n :=
      mem_ports.mpr ⟨v1,Or.inr (by rw [v]; exact fun h => a.par_out hk (bs h))⟩
    refine ⟨v1,?_⟩
    rw [port_unique (a.inlet_cap hk hn.toLegal cut) esc,singleton_subset_iff]
    exact a.enter_key hk (bs v1) w
end Forest

namespace Line
variable (l0 : Line t l T h J P) (a : Forest I r z t)
include l0 a

theorem fence_hull (s : h ∈ t.seen) (hp : p ∈ t.active) (e : t.lt p (t.par h)) :
    Fenced r t p (t.hull r.d J) := by
  intro y hy i hi
  obtain ⟨k,hk,m⟩ := mem_biUnion.mp hi
  have v := l0.full s hk
  apply a.earlier_fence v hp _ y hy i m
  by_cases eq : k = h
  · subst k; exact e
  exact a.ord.trans _ hp _ (a.parent _ s).act _ (a.parent _ v).act e
    (l0.rise a s hk eq)

theorem fence (o : OutEnd I.f r.d t l T) (s : h ∈ t.seen) :
    Fenced r t (t.par h) P := by
  intro y hy i hi e
  obtain ⟨k,hk,m⟩ := mem_biUnion.mp (l0.sub a o hi)
  by_cases n : k = h
  · subst k
    exact a.inhospitable s hy (l0.head a o hi m) e
  exact a.earlier_fence (l0.full s hk) (a.parent _ s).act (l0.rise a s hk n) _ hy _ m e

theorem peel (o : OutEnd I.f r.d t l T) (s : h ∈ t.seen)
    (e : t.own (t.par h) = k) (n : k ∉ J)
    (low : ∀ y ∈ t.takeOut k (t.par h), y ∈ L → y ∈ t.bucket k ∧ t.lt (t.par h) y) :
    Seal r.d r.A (z.labels r) (t.stepSet k h) P L :=
  a.step_seal s e (l0.before a o s e n) ((l0.room a o).trans a.room_live)
    ((a.exterior (l0.nodes a) (a.par_node s e) n).right (l0.sub a o)).disj
    (l0.entrance a o s).disj (fun _ hy => l0.fence a o s _ (a.active (a.par_node s e) hy)) low

theorem seal_more (o : OutEnd I.f r.d t l T) (s : h ∈ t.seen)
    (e : t.own (t.par h) = k) (n : k ∉ J)
    (low : ∀ y ∈ t.takeOut k (t.par h), y ∈ L → y ∈ t.bucket k ∧ t.lt (t.par h) y)
    (ap : Apart r.d (z.labels r) (t.hull r.d (insert k J)) R)
    (lv : R ⊆ r.live I.f) (f : ∀ y ∈ t.bucket k, ∀ i ∈ R, r.d.Tight r.A y i → t.lt (t.par h) y) :
    Seal r.d r.A (z.labels r) (t.stepSet k h) (P ∪ R) L := by
  have sub := (Line.down s e n l0).sub a o
  apply a.step_seal s e
    ((l0.before a o s e n).union (ap.left (subset_union_left.trans sub)))
    (union_subset ((l0.room a o).trans a.room_live) lv) _ _ ?_ low
  · exact disjoint_union_right.mpr
      ⟨((a.exterior (l0.nodes a) (a.par_node s e) n).right (l0.sub a o)).disj,
        ap.disj.mono_left (t.area_sub _ (mem_insert_self ..))⟩
  · exact disjoint_union_right.mpr ⟨(l0.entrance a o s).disj,
      ap.disj.mono_left ((Wood.enter_in s _).trans (t.area_sub _ (mem_insert_of_mem l0.start)))⟩

  · intro y hy i hi
    rcases mem_union.mp hi with m|m
    · exact l0.fence a o s y (a.active (a.par_node s e) hy) _ m
    exact f y hy _ m

/-- It suffices for holes on every nonterminal exit to be later than
the point leading to the next child. -/
theorem firm (o : OutEnd I.f r.d t l T) (g : Firm r.d r.A (z.labels r) T x L)
    (hx : x ∈ L)
    (low : ∀ k ∈ J, k ≠ h → ∀ y ∈ t.takeOut (t.own (t.par k)) (t.par k),
      y ∈ L → y ∈ t.bucket (t.own (t.par k)) ∧ t.lt (t.par k) y) :
    Firm r.d r.A (z.labels r) P x L := by
  induction l0 with
  | last => exact g
  | @down h k J P s e n tail ih =>
    have ne : k ≠ h := fun u => n (u ▸ tail.start)
    have u := low k (mem_insert_of_mem tail.start) ne
    rw [e] at u
    exact (tail.peel a o s e n u).firm (ih fun i hi _ =>
      low i (mem_insert_of_mem hi) (fun eq => n (eq ▸ hi))) hx

theorem private_exit (o : OutEnd I.f r.d t l T) (g : Firm r.d r.A (z.labels r) T x {x}) :
    Firm r.d r.A (z.labels r) P x {x} := by
  induction l0 with
  | last => exact g
  | @down h k J P s e n tail ih =>
    have em := (tail.before a o s e n).inr (tail.has_terminal g.mem)
    apply Seal.firm _ ih (mem_singleton_self _)
    apply tail.peel a o s e n
    intro i hi eq
    have : i = x := mem_singleton.mp eq
    subst i
    exact False.elim (em (mem_union_left _ hi))

end Line
end LDMI
