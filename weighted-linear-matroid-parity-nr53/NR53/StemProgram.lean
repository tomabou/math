import NR53.PinsContact
import NR53.PinsAnswer

/-! A traversal index records the node and its input test. The numerical program receives the corresponding raw argument only. Candidate positions refer to the original axis names. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}

section

abbrev ReplyFn (F : Type) := ℕ → Mem F → Return F

structure Stem (F W : Type) [Field F] (J K : Type*) where
  region : J → Region
  arg : J → Labels.Raw F W
  terminal : K → Labels.Raw F W
  heavy : J → Force.Heavy F
  data : J → Deck.Feed F (Name W)
  price : J → ℕ → ℝ
  nn : ∀ i a, 0 ≤ price i a

namespace Stem
variable (s : Stem F W J K)

def sheet (i : J) := (s.data i).1
def matrix (i : J) := (s.data i).2.1
def dir (i : J) := (s.data i).2.2.1
def size (i : J) := (s.data i).2.2.2.1
def pin (i : J) := (s.data i).2.2.2.2
def gate (i : J) := (s.sheet i).tags (s.size i)
def table (i : J) := (s.sheet i).table (s.matrix i)
def pool (i : J) (b : Bool) := (s.sheet i).pool b F
def key (i : J) (b : Bool) (j : ℕ) := (s.sheet i).atSlot b j
def handle (i : J) (k : ℕ) := s.dir i ((s.sheet i).owner k)
def callback (i : J) (g : ReplyFn F) (b : Bool) : Child F IDs :=
  fun j => g (s.key i b j)

def menu (b : Bool) (g : J → ReplyFn F) : Menu F W J where
  pool i := s.pool i b
  raw i := (s.sheet i).targets b (s.dir i)
  emptyId := noneChosen
  get i := s.callback i (g i) b
  price i j := s.price i (s.key i b j)
  nn i _ := s.nn i _

def plan (g : J → ReplyFn F) : Run F W J K where
  region := s.region
  arg := s.arg
  heavy := s.heavy
  left := s.menu true g
  right := s.menu false g
  table := s.table
  size := s.size
  pin := s.pin
  tags := s.gate
  output i := answer (count (s.arg i)) ((s.sheet i).n true)
  kind := branch
  terminal := s.terminal
  result k := Labels.terminal (s.terminal k)

def ready (i : J) (g : ReplyFn F) :=
  Proper (s.pool i true) (s.pool i false) (s.table i) noneChosen noneChosen
    (s.callback i g true) (s.callback i g false)

def finished (i : J) (g : ReplyFn F) (o : Results F IDs) :=
  Pool.Solved (s.pool i true) (s.pool i false) (s.table i) noneChosen noneChosen
    (s.callback i g true) (s.callback i g false) o

def output (i : J) (o : Results F IDs) :=
  Pins.response (s.sheet i) (s.matrix i) (count (s.arg i)) (s.size i) (s.pin i) o

def localMenu (i : J) (b : Bool) (g : ReplyFn F) : Menu F W Unit where
  pool _ := s.pool i b
  raw _ := (s.sheet i).targets b (s.dir i)
  emptyId := noneChosen
  get _ := s.callback i g b
  price _ _ := 0
  nn _ _ := le_rfl

def choices (i : J) (g : ReplyFn F) :=
  (s.localMenu i true g).batch.both (s.localMenu i false g).batch (fun _ => s.table i) ()

def node (i : J) (g : ReplyFn F) := s.output i (s.choices i g)

theorem exact (g : J → ReplyFn F) (i : J) : (s.plan g).val i = s.node i (g i) := rfl

theorem solved (i : J) (g : ReplyFn F) (h : s.ready i g) : s.finished i g (s.choices i g) := by
  have t : (s.localMenu i true g).Setup (s.localMenu i false g) (fun _ => s.table i) := fun _ => h
  exact t.solved (square_product F 1 zero_lt_one) (by norm_num) ()

end Stem

end

/-! The logical obligations are pointwise: identify child arguments only on eligible tests and show that successful child replies yield a valid local substitution. There is no recursive time or correctness hypothesis. -/
namespace Stem
variable {s : Stem F W J K}

section
variable (s)

def input : J ⊕ K → Labels.Raw F W := Sum.elim s.arg s.terminal
def rank : J ⊕ K → ℕ := Sum.elim (fun i => (s.region i).level) (fun _ => 0)
def budget (δ : ℝ) : J ⊕ K → ℝ := Sum.elim (fun i => (s.region i).time δ) (fun _ => 1)

def ask (i : J) (k : ℕ) (z : Mem F) := (s.handle i k,z)

structure Contract (s : Stem F W J K) where
  claim : J ⊕ K → Return F → Prop
  need : J → ℕ → Mem F → Prop
  accepts : J → ℕ → Mem F → Return F → Prop

namespace Contract
variable {s} (r : s.Contract)

def Good (i : J) (g : ReplyFn F) :=
  ∀ k z, r.need i k z → r.accepts i k z (g k z)

def ChildAt (δ : ℝ) (i : J) (k : ℕ) (z : Mem F) (a : J ⊕ K) :=
  s.input a = s.ask i k z ∧ s.rank a < (s.region i).mid ∧
    s.budget δ a ≤ s.price i k ∧ ∀ y, r.claim a y → r.accepts i k z y

structure Valid (δ : ℝ) : Prop where
  ordinary : ∀ k, r.claim (.inr k) (Labels.terminal (s.terminal k))
  live : ∀ i b j, j < (s.pool i b).n → ∀ z,
    Substitute.value (s.pool i b).t j (s.pool i b).o z (s.pool i b).start = 1 →
    (s.pool i b).needs j z = true → r.need i (s.key i b j) ((s.pool i b).pull j z)
  edge : ∀ i k z, r.need i k z → ∃ a, r.ChildAt δ i k z a
  stable : ∀ i g, r.Good i g → s.ready i g
  node : ∀ i g, r.Good i g → ∀ o, s.finished i g o → r.claim (.inl i) (s.output i o)

end Contract

end

/-! Well-founded semantics for the values at all reachable tests. Only a proof index is chosen here. The raw request must coincide with the handle and scalar vector read by the code. -/
namespace Contract.Valid
variable {r : s.Contract} (v : r.Valid δ)
open scoped Classical

def next (i : J) (k : ℕ) (z : Mem F) (h : r.need i k z) := (v.edge i k z h).choose

theorem next_ok {i : J} {k : ℕ} {z : Mem F} (h : r.need i k z) :
    r.ChildAt δ i k z (v.next i k z h) := (v.edge i k z h).choose_spec

theorem smaller {i : J} {k : ℕ} {z : Mem F} (h : r.need i k z) :
    s.rank (v.next i k z h) < s.rank (.inl i) := by
  have u := (s.region i).inner (n:=0) (Nat.zero_le _)
  apply lt_trans (v.next_ok h).2.1
  change _ < (s.region i).level
  omega

def evaluate (a : J ⊕ K) : Return F :=
  match a with
  | .inr i => Labels.terminal (s.terminal i)
  | .inl i => s.node i (fun k z =>
      if h : r.need i k z then evaluate (v.next i k z h) else Pool.empty F noneChosen)
termination_by s.rank a
decreasing_by exact v.smaller _

def resolve (i : J) : ReplyFn F := fun k z =>
  if h : r.need i k z then v.evaluate (v.next i k z h) else Pool.empty F noneChosen

theorem equation (i : J) : v.evaluate (.inl i) = s.node i (v.resolve i) := by
  rw [evaluate];rfl

theorem at_key {i : J} {k : ℕ} {z : Mem F} (h : r.need i k z) :
    v.resolve i k z = v.evaluate (v.next i k z h) := by rw [resolve,dite_eq_left h]

/-! Simultaneous correctness and stability at all heights. Only the actual outputs of the lower-ranked requests may be used to solve the local matrix. -/
theorem accepts (i : J)
    (ih : ∀ a, s.rank a < s.rank (.inl i) → r.claim a (v.evaluate a)) :
    r.Good i (v.resolve i) := by
  intro k z h
  rw [v.at_key h]
  exact (v.next_ok h).2.2.2 _ (ih _ (v.smaller h))

theorem valid (a : J ⊕ K) : r.claim a (v.evaluate a) := by
  induction a using (measure s.rank).wf.induction with
  | h a ih =>
    cases a with
    | inr k => rw [evaluate];exact v.ordinary k
    | inl i =>
      have m := v.accepts i ih
      rw [equation]
      exact v.node i _ m _ (s.solved i _ (v.stable i _ m))

theorem correct (i : J) : r.Good i (v.resolve i) :=
  v.accepts i (fun a _ => v.valid a)

theorem ready (i : J) : s.ready i (v.resolve i) := v.stable i _ (v.correct i)

theorem evaluated (i : J) : (s.plan v.resolve).val i = v.evaluate (.inl i) :=
  (s.exact v.resolve i).trans (v.equation i).symm

theorem claim (i : J) : r.claim (.inl i) ((s.plan v.resolve).val i) :=
  (v.evaluated i).symm ▸ v.valid (.inl i)

/-! Reconcile the well-founded index with the argument recorded on the machine stack. The selected original axis identifies a pointer without any inverse search during a recursive call. -/
def request (a : J ⊕ K) :=
  Sum.elim ((s.plan v.resolve).row δ) (s.plan v.resolve).leaf a

theorem fields (a : J ⊕ K) :
    (v.request a).arg = s.input a ∧ (v.request a).height = s.rank a ∧
      (v.request a).time = s.budget δ a := by
  cases a <;> exact ⟨rfl,rfl,rfl⟩

theorem result (a : J ⊕ K) : (v.request a).val = v.evaluate a := by
  cases a with
  | inl i => exact (s.exact v.resolve i).trans (v.equation i).symm
  | inr i => rw [evaluate];rfl

theorem sends (b : Bool) : Sends (s.plan v.resolve) δ (s.menu b v.resolve) := by
  intro c h
  have m := v.live c.i b c.j c.lt c.z c.tested h
  let a := v.next _ _ _ m
  have l := v.next_ok m
  have d := v.fields a
  refine ⟨a,d.1.trans (l.1.trans ?_),(v.result a).trans (v.at_key m).symm,
    d.2.1.trans_lt l.2.1,d.2.2.trans_le l.2.2.1⟩
  have t : c.j < (s.sheet c.i).n b := c.lt
  exact Prod.ext (Deck.target_at (s.dir c.i) t).symm rfl

end Contract.Valid

/-! Independent resource conditions use the dimensions of the stored panels and disjoint proper descendant budgets. Constructing the numerical argument is paid by the verified directory scans. -/
structure Bounded (s : Stem F W J K) (δ : ℝ) : Prop where
  start : Paid F s.arg s.heavy (fun i => (s.region i).own δ)
  record : Paid F (fun i => (s.arg i,(s.heavy i).run)) s.data (fun i => (s.region i).own δ)
  works : ∀ i, Force.Heavy.Size (s.heavy i)
  panel : ∀ i, let z := s.region i
    Prefix z.a z.c z.d z.N (s.heavy i)
  size : ∀ i, s.size i ≤ (s.region i).N
  width : ∀ i, (s.sheet i).1 ≤ (s.region i).N+2
  sides : ∀ i, let z := s.region i
    Sides z.a z.c z.d z.N (s.pool i true) (s.pool i false)
  slots : ∀ i, (s.region i).Allocated δ ((s.sheet i).n true) ((s.sheet i).n false)
    (s.price i ∘ s.key i true) (s.price i ∘ s.key i false)
  initial : ∀ i, Labels.initial (s.arg i) = (s.region i).m
  labels : ∀ i, count (s.arg i) ≤ (s.region i).N
  parent : ∀ i, branch (s.arg i) = true
  child : ∀ k, branch (s.terminal k) = false

theorem Bounded.prepare (p : s.Bounded δ) (h : 0 < δ) (g : J → ReplyFn F) :
    Paid F (fun i => (s.arg i,(s.heavy i).run))
      ((s.menu true g).input (s.menu false g) s.table s.size s.pin s.gate)
      (fun i => (s.region i).own δ) :=
  p.record.seq (Deck.paid h s.data s.region p.width p.sides)

theorem Bounded.shape (p : s.Bounded δ) (g : J → ReplyFn F) (v : ∀ i, s.ready i (g i)) :
    (s.plan g).Shape δ :=
  ⟨v,p.works,p.panel,p.sides,p.size,p.slots⟩

/-! A single finite code for the entire recursive proof. The final assertion carries both the client claim and an explicit cost on the same run. -/
namespace Contract.Valid
variable {r : s.Contract} (v : r.Valid δ)
open scoped Classical

include v
theorem layout (h : 0 < δ) (p : s.Bounded δ) : Layout (s.plan v.resolve) δ :=
  ⟨p.shape v.resolve v.ready,rfl,rfl,p.initial,p.labels,fun _ => rfl,rfl,p.parent,p.child,
    fun _ => rfl,v.sends true,v.sends false,p.start,p.prepare h v.resolve⟩

theorem program (h : 0 < δ) (p : s.Bounded δ) (w : Branch.Blank F W) :
    ∃ (c : Code F (Labels.Raw F W) (Return F)) (C : ℕ), ∀ i, ∃! y : Return F × ℕ,
      Returns c (s.arg i) y.1 y.2 ∧ r.claim (.inl i) y.1 ∧
      (y.2:ℝ) ≤ C * target δ (s.region i).m (s.region i).N := by
  obtain ⟨c,C,b⟩ := Layout.program h (v.layout h p) w
  refine ⟨c,C,fun i => ?_⟩
  obtain ⟨y,⟨t,o,e⟩,_⟩ := b i
  have f : y.1 = (s.plan v.resolve).val i := o.out
  exact ⟨y,⟨t,f.symm ▸ v.claim i,e⟩,fun _ g => g.1.symm.trans t⟩

end Contract.Valid

end Stem

end NR53.Recovery
