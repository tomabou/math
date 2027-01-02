import NR53.GroveOrder
import NR53.GrovePick
import NR53.GroveFit
import NR53.GroveTop
import NR53.PagePath

/-! A sample records a nonbinary component at the end of one contraction. Its order distinguishes a change of pivot side at identical support. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
section
open Finset Contacts
open scoped Classical
variable {I : Type} [DecidableEq I]

section

abbrev Sample (I : Type) := Finset I × Bool

namespace Sample
variable {M : Finset I} {x y z : Sample I} {E L : Finset (Sample I)} {i : I}

def color (M : Finset I) (x : Sample I) : Sample I := (x.1 ∩ M,x.2)
def index (M : Finset I) (x : Sample I) := score (x.1 ∩ M) x.2
def le (M : Finset I) (x y : Sample I) := x.1 ⊆ y.1 ∧ index M x ≤ index M y

theorem refl (M : Finset I) (x : Sample I) : le M x x := ⟨Subset.rfl,le_rfl⟩

theorem le.trans (d : le M x y) (e : le M y z) : le M x z := ⟨d.1.trans e.1,d.2.trans e.2⟩

theorem le.eq (d : le M x y) (t : index M x = index M y) : color M x = color M y := by
  have s : x.1 ∩ M ⊆ y.1 ∩ M := inter_subset_inter_right d.1
  have u : (x.1 ∩ M).card = (y.1 ∩ M).card ∧ x.2 = y.2 := by
    unfold index score at t
    cases a : x.2 <;> cases b : y.2 <;> simp [a,b] at t ⊢ <;> omega
  exact Prod.ext (eq_of_subset_of_card_le s u.1.ge) u.2

theorem le.antisymm (d : le M x y) (e : le M y x) : x = y :=
  Prod.ext (Subset.antisymm d.1 e.1) (Prod.mk.inj (d.eq (le_antisymm d.2 e.2))).2

theorem eq_index (e : color M x = color M y) : index M x = index M y := by
  obtain ⟨u,t⟩ := Prod.mk.inj e
  rw [index,index,u,t]

theorem advance (s : x.1 ⊆ y.1) (r : x.1 ∩ M = y.1 ∩ M → x.2 = y.2 ∨ (x.2 = true ∧ y.2 = false)) :
    le M x y := by
  refine ⟨s,?_⟩
  by_cases d : x.1 ∩ M = y.1 ∩ M
  · rcases r d with t|⟨u,v⟩
    · rw [index,index,d,t]
    simp [index,score,d,u,v]
  have b := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_inter_right s,d⟩)
  unfold index score
  split <;> split <;> omega

structure Trace (M : Finset I) (E : Finset (Sample I)) : Prop where
  live : ∀ x ∈ E, (x.1 ∩ M).Nonempty
  chain : ∀ x ∈ E, ∀ y ∈ E, ∀ i ∈ x.1, i ∈ y.1 → le M x y ∨ le M y x

end Sample

end

/-! Combine the records of disjoint current components and optionally add the newly formed parent. -/
namespace Sample
variable {M : Finset I} {x y z : Sample I} {E L : Finset (Sample I)} {i : I}

section
variable {H : Type} [Fintype H] {S : Set H} {X : H → Sample I} {R : H → Finset (Sample I)}

def gather (S : Set H) (R : H → Finset (Sample I)) :=
  (univ.filter (fun j => j ∈ S)).biUnion R

@[simp] theorem mem_gather : x ∈ gather S R ↔ ∃ j ∈ S, x ∈ R j := by
  simp [gather]

structure Past (M : Finset I) (x : Sample I) (E : Finset (Sample I)) : Prop extends Trace M E where
  last : E = ∅ ∨ x ∈ E
  bounded : ∀ y ∈ E, le M y x

theorem atom (M : Finset I) (x : Sample I) : Past M x ∅ := by
  constructor
  · constructor <;> simp
  · exact .inl rfl
  simp

structure Parts (M : Finset I) (S : Set H) (X : H → Sample I) (R : H → Finset (Sample I)) : Prop where
  history : ∀ j ∈ S, Past M (X j) (R j)
  separate : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → Disjoint (X j).1 (X k).1

namespace Parts
variable (h : Parts M S X R)
include h

theorem same {j k : H} (a : j ∈ S) (d : k ∈ S) (m : i ∈ (X j).1) (n : i ∈ (X k).1) :
    j = k := by
  by_contra e
  exact disjoint_left.mp (h.separate j a k d e) m n

theorem forest : Trace M (gather S R) := by
  constructor
  · intro x p
    obtain ⟨j,v,t⟩ := mem_gather.mp p
    exact (h.history _ v).live _ t
  intro x p y q i m n
  obtain ⟨j,v,t⟩ := mem_gather.mp p
  obtain ⟨k,u,r⟩ := mem_gather.mp q
  have e := h.same v u (((h.history _ v).bounded _ t).1 m) 
    (((h.history _ u).bounded _ r).1 n)
  subst k
  exact (h.history _ v).chain _ t _ r _ m n

theorem join (a : (x.1 ∩ M).Nonempty)
    (b : ∀ j ∈ S, (X j ∈ R j) → le M (X j) x) :
    Past M x (insert x (gather S R)) := by
  have d (y : Sample I) (e : y ∈ gather S R) : le M y x := by
    obtain ⟨j,v,t⟩ := mem_gather.mp e
    rcases (h.history _ v).last with w|w
    · simp [w] at t
    exact ((h.history _ v).bounded _ t).trans (b _ v w)
  refine ⟨⟨?_,?_⟩,.inr (mem_insert_self _ _),?_⟩
  · intro y u
    rcases mem_insert.mp u with rfl|p
    · exact a
    exact h.forest.live _ p
  · intro y u z v i m n
    rcases mem_insert.mp u with rfl|p <;> rcases mem_insert.mp v with rfl|q
    · exact .inl (refl _ _)
    · exact .inr (d _ q)
    · exact .inl (d _ p)
    exact h.forest.chain _ p _ q _ m n
  intro y u
  exact (mem_insert.mp u).elim (fun e => by rw [e]; exact refl _ _) (d _)

end Parts

end

/-! Take attained endpoints within each color of a finite record of formations. A shared marked row proves comparability within a color. -/
abbrev Key (M : Finset I) (E : Finset (Sample I)) := ↥(E.image (color M))
def key (M : Finset I) (h : x ∈ E) : Key M E := ⟨color M x,mem_image_of_mem _ h⟩

structure Ends (M : Finset I) (E : Finset (Sample I)) where
  trace : Trace M E
  low : Key M E → Sample I
  high : Key M E → Sample I
  first : ∀ a, low a ∈ E ∧ color M (low a) = a.val
  last : ∀ a, high a ∈ E ∧ color M (high a) = a.val
  start : ∀ x (h : x ∈ E), le M (low (key M h)) x
  finish : ∀ x (h : x ∈ E), le M x (high (key M h))

theorem Trace.same (h : Trace M E) (e : x ∈ E) (f : y ∈ E)
    (t : color M x = color M y) (u : x.1.card ≤ y.1.card) : le M x y := by
  obtain ⟨i,m⟩ := h.live x e
  have v : i ∈ y.1 ∩ M := (Prod.mk.inj t).1 ▸ m
  rcases h.chain x e y f i (mem_inter.mp m).1 (mem_inter.mp v).1 with r|r
  · exact r
  exact ⟨(eq_of_subset_of_card_le r.1 u).symm.subset,(eq_index t).le⟩

theorem Trace.ends (h : Trace M E) : Nonempty (Ends M E) := by
  let s (k : Key M E) := E.filter fun x => color M x = k.val
  have live (k : Key M E) : (s k).Nonempty := by
    obtain ⟨x,m,e⟩ := mem_image.mp k.property
    exact ⟨x,mem_filter.mpr ⟨m,e⟩⟩
  choose lo l p using fun k => exists_min_image (s k) (fun x => x.1.card) (live k)
  choose hi u q using fun k => exists_max_image (s k) (fun x => x.1.card) (live k)
  have m (x : Sample I) (r : x ∈ E) : x ∈ s (key M r) := mem_filter.mpr ⟨r,rfl⟩
  refine ⟨⟨h,lo,hi,fun k => mem_filter.mp (l k),fun k => mem_filter.mp (u k),?_,?_⟩⟩
  · intro x r
    obtain ⟨d,e⟩ := mem_filter.mp (l (key M r))
    exact h.same d r e (p _ _ (m _ r))
  intro x r
  obtain ⟨d,e⟩ := mem_filter.mp (u (key M r))
  exact h.same r d e.symm (q _ _ (m _ r))

/-! The attained first and last components with a fixed set of marked axes and pivot side form the required ordered forest. -/
namespace Ends
variable (q : Ends M E) {a c : Key M E}

def A (u : Key M E) := (q.low u).1
def B (u : Key M E) := (q.high u).1
def side (u : Key M E) := (q.high u).2
def mode (u : Key M E) := decide (q.A u ≠ q.B u)

theorem on_key (a : Key M E) : key M (q.last a).1 = a := Subtype.ext (q.last a).2

theorem bounds (a : Key M E) : le M (q.low a) (q.high a) := by
  have t := q.start _ (q.last a).1
  rw [q.on_key] at t
  exact t

theorem fix (a : Key M E) : q.A a ∩ M = q.B a ∩ M :=
  (Prod.mk.inj ((q.first a).2.trans (q.last a).2.symm)).1

theorem before (l : le M (q.high a) (q.high c)) (m : a ≠ c) :
    q.B a ⊆ q.A c ∧ index M (q.high a) < index M (q.high c) := by
  have u : index M (q.high a) < index M (q.high c) := 
    lt_of_le_of_ne l.2 (fun t => m (Subtype.ext
      ((q.last a).2.symm.trans ((l.eq t).trans (q.last c).2))))
  obtain ⟨i,p⟩ := q.trace.live _ (q.last a).1
  have j : i ∈ q.A c ∩ M := by
    rw [q.fix]
    exact inter_subset_inter_right l.1 p
  rcases q.trace.chain _ (q.last a).1 _ (q.first c).1 i 
      (mem_inter.mp p).1 (mem_inter.mp j).1 with t|t
  · exact ⟨t.1,u⟩
  have e := eq_index ((q.first c).2.trans (q.last c).2.symm)
  exact (not_lt_of_ge (e ▸ t.2) u).elim

theorem grove : Grove M q.A q.B q.side := by
  refine ⟨fun a => (q.bounds a).1,q.fix,fun a => q.trace.live _ (q.last a).1,?_⟩
  intro a c i u v
  by_cases b : a = c
  · exact .inl b
  rcases q.trace.chain _ (q.last a).1 _ (q.last c).1 _ u v with p|p
  · exact .inr (.inl (q.before p b))
  exact .inr (.inr (q.before p (Ne.symm b)))

end Ends

/-! Local pasts are restrictions of the global formation record. The claim also handles a change of pivot on an unchanged support. -/
section
variable {H : Type} [Fintype H] {S : Set H} {X : H → Sample I} {R : H → Finset (Sample I)}

section

structure Inside (M : Finset I) (E : Finset (Sample I)) (x : Sample I)
    (L : Finset (Sample I)) : Prop where
  sub : L ⊆ E
  past : x ∈ L → ∀ y ∈ E, le M y x → y ∈ L

namespace Parts
variable {j k : H} (h : Parts M S X R)
include h

theorem locate (v : j ∈ S) (m : y ∈ gather S R) (s : i ∈ y.1) 
    (t : i ∈ (X j).1) : y ∈ R j := by
  obtain ⟨k,b,a⟩ := mem_gather.mp m
  have g := h.same v b t (((h.history _ b).bounded _ a).1 s)
  exact g.symm ▸ a

theorem outside (v : j ∈ S) : Inside M (gather S R) (X j) (R j) := by
  refine ⟨fun _ u => mem_gather.mpr ⟨j,v,u⟩,fun _ y a r => ?_⟩
  obtain ⟨i,b⟩ := h.forest.live _ a
  exact h.locate v a (mem_inter.mp b).1 (r.1 (mem_inter.mp b).1)

theorem child (v : j ∈ S)
    (e : Inside M E x (insert x (gather S R))) 
    (p : X j ∈ R j → le M (X j) x) : Inside M E (X j) (R j) := by
  have a := h.outside v
  refine ⟨fun _ m => e.sub (mem_insert_of_mem (a.sub m)),fun w y u g => ?_⟩
  rcases mem_insert.mp (e.past (mem_insert_self _ _) y u (g.trans (p w))) with r|r
  · exact ((g.antisymm (r.symm ▸ p w)).symm ▸ w)
  exact a.past w y r g

theorem finish (v : j ∈ S) (a : X j ∈ R j) (q : Ends M (gather S R)) :
    q.high (key M ((h.outside v).sub a)) = X j := by
  have u := q.finish _ ((h.outside v).sub a)
  obtain ⟨i,r⟩ := (h.history _ v).live _ a
  have l := (mem_inter.mp r).1
  exact ((h.history _ v).bounded _ (h.locate v (q.last _).1 (u.1 l) l)).antisymm u

end Parts

end

/-! A different color closes a child class. With no child of the same color the parent is the first record of a new class. -/
namespace Parts
variable {j k : H} (h : Parts M S X R)

section

include h

variable (q : Ends M E) (e : Inside M E x (insert x (gather S R)))
  (step : ∀ j ∈ S, X j ∈ R j → le M (X j) x)
include q e step

theorem closed (v : j ∈ S) (a : X j ∈ R j)
    (c : color M (X j) ≠ color M x) :
    q.high (key M ((h.child v e (step _ v)).sub a)) = X j := by
  let k := key M ((h.child v e (step _ v)).sub a)
  have r : le M (X j) (q.high k) := q.finish _ _
  have u := step _ v a
  have ix : index M (q.high k) = index M (X j) := eq_index (q.last _).2
  have less : index M (q.high k) < index M x :=
    ix.trans_lt (lt_of_le_of_ne u.2 (fun f => c (u.eq f)))
  obtain ⟨i,t⟩ := (h.history _ v).live _ a
  have l := (mem_inter.mp t).1
  have g := (q.last k).1
  have y : le M (q.high k) x :=
    (q.trace.chain _ g _ (e.sub (mem_insert_self _ _)) _ (r.1 l) (u.1 l)).resolve_right
      (fun f => (not_le_of_gt less) f.2)
  have o := e.past (mem_insert_self _ _) _ g y
  have d := (mem_insert.mp o).resolve_left (fun w => less.ne (congrArg (index M) w))
  exact ((h.history _ v).bounded _ (h.locate v d (r.1 l) l)).antisymm r

theorem opens (a : ∀ j ∈ S, X j ∈ R j → color M (X j) ≠ color M x) :
    q.low (key M (e.sub (mem_insert_self _ _))) = x := by
  let k := key M (e.sub (mem_insert_self _ _))
  have w : le M (q.low k) x := q.start _ _
  rcases mem_insert.mp (e.past (mem_insert_self _ _) _ (q.first k).1 w) with t|t
  · exact t
  obtain ⟨j,d,r⟩ := mem_gather.mp t
  have u := h.history j d
  rcases u.last with r₀|p
  · simp [r₀] at r
  have l := step j d p
  have y : index M (q.low k) = index M x := eq_index (q.first _).2
  exact (a j d p (l.eq (le_antisymm l.2 (y.symm.trans_le (u.bounded _ r).2)))).elim

end

/-! Locate each class below a new parent in the history of one of the actual children. -/
section

include h

variable [Fintype I]
variable (q : Ends M E) (e : Inside M E x (insert x (gather S R)))
  (step : ∀ j ∈ S, X j ∈ R j → le M (X j) x)
include q e step

variable (fresh : ∀ j ∈ S, X j ∈ R j → color M (X j) ≠ color M x)
include fresh

theorem subordinate (v : j ∈ S) (a : X j ∈ R j) :
    Grove.prior M q.B q.side (key M ((h.child v e (step _ v)).sub a))
      (key M (e.sub (mem_insert_self _ _))) := by
  have u := step j v a
  have s := (q.finish _ (e.sub (mem_insert_self _ _)))
  have l := h.closed q e step v a (fresh _ v a)
  have p := (u.trans s)
  refine ⟨?_,?_⟩
  · rw [Ends.B,l]
    exact p.1
  change index M (q.high _) < index M (q.high _)
  rw [l]
  exact lt_of_lt_of_le (lt_of_le_of_ne u.2 (fun d => fresh _ v a (u.eq d))) s.2

theorem find_child {c : Key M E}
    (r : Grove.prior M q.B q.side c (key M (e.sub (mem_insert_self _ _)))) :
    ∃ j, ∃ v : j ∈ S, ∃ a : X j ∈ R j, 
      c = key M ((h.child v e (step _ v)).sub a) ∨
        Grove.prior M q.B q.side c (key M ((h.child v e (step _ v)).sub a)) := by
  have d := q.grove.before r
  unfold Ends.A at d
  rw [h.opens q e step fresh] at d
  have z := eq_index (q.last (key M (e.sub (mem_insert_self _ _)))).2
  have l : index M (q.high c) < index M x := lt_of_lt_of_eq r.2 z
  have f := e.past (mem_insert_self _ _) _ (q.last c).1 ⟨d,l.le⟩
  obtain ⟨j,v,b⟩ := mem_gather.mp
    ((mem_insert.mp f).resolve_left (fun u => l.ne (congrArg (index M) u)))
  have t := h.history j v
  rcases t.last with w|a
  · simp [w] at b
  refine ⟨j,v,a,?_⟩
  have u := t.bounded _ b
  rcases u.2.eq_or_lt with m|m
  · exact .inl (Subtype.ext ((q.last c).2.symm.trans (u.eq m)))
  right
  have k := h.closed q e step v a (fresh _ v a)
  change q.B c ⊆ (q.high _).1 ∧ index M (q.high c) < index M (q.high _)
  rw [k]
  exact ⟨u.1,m⟩

end

/-! The child chosen by the accounting region is located by one test of the current child and parent row counts. No information from later steps enters the choice. -/
section

include h

variable [Fintype I]
variable (q : Ends M E) (e : Inside M E x (insert x (gather S R)))
  (step : ∀ j ∈ S, X j ∈ R j → le M (X j) x)
include q e step

variable (fresh : ∀ j ∈ S, X j ∈ R j → color M (X j) ≠ color M x)
include fresh

theorem immediate (v : j ∈ S) (a : X j ∈ R j) :
    Grove.direct M q.B q.side (key M ((h.child v e (step _ v)).sub a))
      (key M (e.sub (mem_insert_self _ _))) := by
  refine ⟨h.subordinate q e step fresh v a,?_⟩
  rintro ⟨c,u,d⟩
  obtain ⟨k,w,b,t⟩ := h.find_child q e step fresh d
  have l := h.closed q e step v a (fresh _ v a)
  have r := h.closed q e step w b (fresh _ w b)
  have m : Grove.prior M q.B q.side (key M ((h.child v e (step _ v)).sub a))
      (key M ((h.child w e (step _ w)).sub b)) := by
    rcases t with g|g
    · exact g ▸ u
    exact ⟨u.1.trans g.1,u.2.trans g.2⟩
  have s := m.1
  unfold Ends.B at s
  rw [l,r] at s
  obtain ⟨i,u⟩ := (h.history _ v).live _ a
  have z := (mem_inter.mp u).1
  have g := h.same v w z (s z)
  subst k
  exact lt_irrefl _ m.2

variable {t : Key M E → Option (Key M E)} (p : Grove.Main M q.B q.side t)
include p

theorem checked (v : j ∈ S) (a : X j ∈ R j) :
    t (key M (e.sub (mem_insert_self _ _))) = some (key M ((h.child v e (step _ v)).sub a)) ↔
      (x.1 ∩ M).card < ((X j).1 ∩ M).card * 2 := by
  rw [p.direct_iff (h.immediate q e step fresh v a)]
  have u := (q.last (key M (e.sub (mem_insert_self _ _)))).2
  unfold Grove.tooBig Ends.B
  rw [(Prod.mk.inj u).1,h.closed q e step v a (fresh _ v a)]
 
theorem present {c : Key M E} (l : t (key M (e.sub (mem_insert_self _ _))) = some c) :
    ∃ j, ∃ v : j ∈ S, ∃ a : X j ∈ R j, c = key M ((h.child v e (step _ v)).sub a) := by
  have g := p.picks (key M (e.sub (mem_insert_self _ _)))
  rw [l] at g
  obtain ⟨j,v,a,r⟩ := h.find_child q e step fresh g.1
  refine ⟨j,v,a,?_⟩
  rcases r with s|s
  · exact s
  rcases g.2 _ (h.subordinate q e step fresh v a) with f|f|f
  · exact f.symm
  · exact (lt_asymm s.2 f.2).elim
  obtain ⟨i,z⟩ := q.grove.pos c
  have u := (mem_inter.mp z).1
  exact (disjoint_left.mp f.1 (s.1 u) u).elim

end

end Parts

end

end Sample

end

/-! A finite catalog for a completed run, used only in specifications. The code has the same initial mass for every possible catalog. -/
section
open Finset Recovery Recovery.Book Wedge Wedge.Recover
open scoped Classical
open Sample
variable {n p : ℕ} {M : Finset (Fin n)} {E : Finset (Sample (Fin n))}

section

structure Model (M : Finset (Fin n)) (E : Finset (Sample (Fin n))) extends Ends M E where
  target : Key M E → Option (Key M E)
  main : Grove.Main M toEnds.B toEnds.side target

def massOf (M : Finset (Fin n)) := 2*M.card+1

theorem model (h : Sample.Trace M E) : Nonempty (Model M E) := by
  obtain ⟨q⟩ := h.ends
  obtain ⟨t,l⟩ := q.grove.main
  exact ⟨q,t,l⟩

namespace Model
variable (q : Model M E)

def region := q.toEnds.grove.region q.main.picks
def node (c : Key M E) (b : Bool) := q.region (some (c,b))

theorem mass (e : Grove.Vertex (Key M E)) : (q.region e).m = massOf M :=
  (q.toEnds.grove.size q.main.picks e).1

theorem scale (e : Grove.Vertex (Key M E)) : n + 1 ≤ (q.region e).N ∧ 
    (q.region e).N ≤ 12*(n+1) := by
  simpa [region] using (q.toEnds.grove.size q.main.picks e).2

theorem names {c : Key M E} {b : Bool} (d : p ≤ n) : p ≤ (q.node c b).N :=
  d.trans ((Nat.le_succ _).trans (q.scale _).1)

end Model

end

/-! Two pointers per current component. The lower pointer is retained during extensions. The running selector table contains only scalar depth and address entries. -/
section
variable {F : Type} [Field F] [DecidableEq F] {q : Model M E} {c : Key M E}
  {pin : Fin n} {T P : Tagged F (Fin n) (Fin p)} {X L : Set (Fin n)}
  {π ρ τ : Fin n → ℤ} {B D₀ : Recovery.Book F} {W V : Set ℕ} {s : ℕ}

abbrev Slot := (Pointer × Pointer) × ℕ × Mem Selector

namespace Slot
def root (a : Slot) := a.1.1
def head (a : Slot) := a.1.2
def depth (a : Slot) := a.2.1
def table (a : Slot) := a.2.2
def single (x : Pointer) : Slot := ((x,x),0,fun _ => (0,0))
def extend (a : Slot) (s : ℕ) (y : Mem Selector) : Slot :=
  ((a.root,(true,s,1)),a.depth+1,y)
end Slot

def Bottom (q : Model M E) (c : Key M E) (T : Tagged F (Fin n) (Fin p)) 
    (pin : Fin n) (π τ : Fin n → ℤ) (X : Set (Fin n)) (a : Slot)
    (B : Recovery.Book F) (W : Set ℕ) : Prop :=
  ∃ (P : Tagged F (Fin n) (Fin p)) (ρ : Fin n → ℤ),
    Realizes ρ τ (forget P) (stars F pin (q.A c)) ∧
    Extends pin P T ρ π (q.A c) X ∧
    Book.available P pin (q.A c) ρ τ a.root (some (q.node c false)) (massOf M) B W

def Warm (q : Model M E) (c : Key M E) (T : Tagged F (Fin n) (Fin p)) 
    (pin : Fin n) (π τ : Fin n → ℤ) (X : Set (Fin n)) (a : Slot)
    (B : Recovery.Book F) (W : Set ℕ) : Prop :=
  a.head = (true,a.head.2.1,1) ∧ a.head.2.1 ∈ W ∧ 
  B a.head.2.1 = junction F n a.table ∧ 
  Strand T pin X π τ (q.node c true) B W a.table (a.depth-1)

structure Stored (q : Model M E) (c : Key M E) (T : Tagged F (Fin n) (Fin p)) 
    (pin : Fin n) (π τ : Fin n → ℤ) (X : Set (Fin n)) (a : Slot)
    (B : Recovery.Book F) (W : Set ℕ) : Prop where
  base : Bottom q c T pin π τ X a B W
  depth : a.depth = 0 ↔ X = ↑(q.A c)
  first : a.depth = 0 → a.head = a.root ∧ 
    Book.available T pin X π τ a.root (some (q.node c false)) (massOf M) B W
  later : a.depth ≠ 0 → Warm q c T pin π τ X a B W

end

end

end NR53.Packing
