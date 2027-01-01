import LDMI.Interior

/-! Routes whose terminal piece is an old exit. This includes a route
to any previously active point as well as a fixed-hole certificate for
a real pair on a forward side. -/

open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h a b u v : V} {t : Wood V} {m : V → V}
  {J P Q S L T : Finset V} {d : Dual V W} {A : Mat V K}
set_option linter.unusedSectionVars false

theorem Firm.localize (g : Firm d A J P x S) (e : ∀ i ∈ P, i ∈ L → i ∈ S) :
    Firm d A J P x L := by
  obtain ⟨m,h⟩ := g
  exact ⟨m,h.toOpenRoute,fun n hn p => h.force n hn (fun i hi => e i (ports_subset hi) (p hi))⟩

theorem Ordered.trans_le {lt : V → V → Bool} (o : Ordered S lt) (hi : i ∈ S)
    (hj : j ∈ S) (hk : k ∈ S) (e : lt i j) (g : ¬lt k j) : lt i k := by
  by_cases n : j = k
  · subst k; exact e
  exact o.trans _ hi _ hj _ hk e ((o.trich _ hj _ hk n).resolve_right g)

theorem Line.ancestor (l : Line t h T k L P) (hj : j ∈ L) (n : j ≠ k) :
    t.own (t.par j) ∈ L := by
  induction l with
  | last => simp_all
  | @down k i S T s e nj tail ih =>
    by_cases u : j = i
    · subst j; rw [e]; exact mem_insert_self ..
    exact mem_insert_of_mem (ih ((mem_insert.mp hj).resolve_left n) u)

theorem Line.parent_before (l : Line t h T k L P) (f : Forest I r z t) (hx : x ∈ t.bucket h)
    (hj : j ∈ L) (s : j ∈ t.seen) : t.lt (t.par j) x := by
  induction l with
  | last =>
    have e := mem_singleton.mp hj
    subst j; exact (f.parent _ s).before _ hx
  | @down k i S T c e nj tail ih =>
    rcases mem_insert.mp hj with m|m
    · subst j; exact (Line.down c e nj tail).bound f s hx
    exact ih m

namespace Gather
variable (w : Gather I r z t J a b)
include w
local notation "U" => r.d.group J
local notation "H" => t.combine r z I.f J a b
local notation "p" => t.par a
local notation "tip" => I.f.mate b

theorem key_tip : tip ∉ t.newKeys J a := fun e => w.no_tip (w.keys e)
theorem allow_tip (x : V) : tip ∉ t.allowed J a x := fun e => w.key_tip (Wood.mem_allowed.mp e).1

theorem line_sub (l : Line t h T k L P) (sub : L ⊆ J) (o : OutEnd I.f r.d t h T) :
    P ⊆ U := (l.sub w.tree o).trans (w.group_sub sub)

theorem no_line (l : Line t h T k L P) (sub : L ⊆ J) (o : OutEnd I.f r.d t h T) :
    ∀ i ∈ P, ¬ r.d.Tight r.A p i := by
  have hk := sub l.start
  intro i hi e
  have m := l.fence w.tree o (w.sub hk) p w.pa _ hi e
  rcases w.early k hk with u|u
  · exact w.tree.ord.irrefl _ w.pa (by rwa [← u] at m)
  exact w.tree.ord.asymm w.pa (w.tree.parent k (w.sub hk)).act u m

theorem down (l : Line t h T k L P) (sub : L ⊆ J) (eq : t.par k = p)
    (o : OutEnd I.f r.d t h T) (g : Firm r.d r.A (z.labels r) P x S) (hx : x ∈ S)
    (n : tip ∉ S) :
    Carries I.f (H).d b (insert tip (t.base k ∪ P)) ∧
    Firm (H).d (H).A ((H).d.below b) (insert tip (t.base k ∪ P)) x S := by
  have hk := sub l.start
  have c := w.sub hk
  have hs := w.line_sub l sub o
  have bs := (w.tree.base_area c).trans (w.area hk)
  have ap := l.entrance w.tree o c
  refine ⟨w.carries (union_subset bs hs) (l.packed w.tree o c (w.tree.base_end c)),?_⟩
  rw [show insert tip (t.base k ∪ P) = {tip} ∪ t.base k ∪ P by grind]
  exact (w.tip_seal hk eq hs (ap.left (w.tree.base_sub c)) ap.disj n
    (w.no_line l sub o)).firm (w.firm hs g) hx

theorem down_key (l : Line t h (t.takeOut h x) k L P) (sub : L ⊆ J)
    (eq : t.par k = p) (hx : x ∈ t.bucket h) :
    Carries I.f (H).d b (insert tip (t.base k ∪ P)) ∧
    Firm (H).d (H).A ((H).d.below b) (insert tip (t.base k ∪ P)) x (t.allowed J a x) := by
  have node := l.end_node w.tree
  have ax := w.tree.active node hx
  have key := w.active_mem ax (w.area (sub l.finish) (w.tree.bucket_in node hx))
  have o := w.tree.out_end hx
  have g := w.tree.out_firm node hx
  apply w.down l sub eq o _ (w.self key) (w.allow_tip x)
  apply l.firm w.tree o
    (g.localize fun _ hi => w.allow_exit (sub l.finish) hx (o.sub hi)) (w.self key)
  intro i hi ne y hy e
  have s := w.sub (sub hi)
  have pa := (w.tree.parent _ s).act
  have u := w.tree.out_sub (w.tree.reach pa) (w.tree.key pa) hy
  have ky := w.keys_output (sub (l.ancestor hi ne)) u (Wood.mem_allowed.mp e).1
  have ay := w.tree.active (w.tree.reach pa) ky
  exact ⟨ky,w.tree.ord.trans_le pa ax ay (l.parent_before w.tree hx hi s)
    (w.old_allowed ax ay e)⟩

theorem down_fixed (l : Line t h T k L P) (sub : L ⊆ J) (eq : t.par k = p)
    (o : OutEnd I.f r.d t h T) (g : Firm r.d r.A (z.labels r) T x {x}) :
    Carries I.f (H).d b (insert tip (t.base k ∪ P)) ∧
    Firm (H).d (H).A ((H).d.below b) (insert tip (t.base k ∪ P)) x {x} := by
  have n : x ≠ tip := w.ins.lt (w.old (w.line_sub l sub o (l.has_terminal g.mem)))
  exact w.down l sub eq o (l.private_exit w.tree o g) (mem_singleton_self _)
    (by simp [Ne.symm n])

end Gather
end LDMI
