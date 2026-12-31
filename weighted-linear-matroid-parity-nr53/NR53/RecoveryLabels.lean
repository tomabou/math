import NR53.RecoverySlots
import NR53.PoolNamed

/-! A plan links the physical request to its two-terminal instance, candidate pools, true child results and final output. The code can see only the raw arguments. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Contacts Substitute Branch
variable {F : Type} [Field F] {δ : ℝ}
open Substitute.Pool

section
variable [DecidableEq F] {X A Y U V : Type} {J K : Type*}

section

structure Plan (F X A Y U V : Type) [Field F] [DecidableEq F] (J K : Type*) where
  region : J → Region
  arg : J → U
  heavy : J → Force.Heavy F
  left : Requests F X Y J
  right : Requests F A Y J
  table : J → Grid F
  size : J → ℕ
  pin : J → ℕ
  tags : J → Tags
  output : J → Requests.Answer F Y → V
  kind : U → Bool
  terminal : K → U
  result : K → V

namespace Plan
variable (p : Plan F X A Y U V J K)

def ans := p.left.answer p.right p.table p.size p.pin p.tags
def val (i : J) := p.output i (p.ans i)

def row (δ : ℝ) (i : J) := (p.region i).request δ (p.arg i) (p.val i)
def leaf (k : K) : Request U V := ⟨p.terminal k,p.result k,0,1⟩
def step (i : J) := (p.region i).mid
def localTime (δ : ℝ) (i : J) := (p.region i).own δ
def budget (δ : ℝ) (i : J) := target δ (p.region i).m (p.region i).N

structure Shape (δ : ℝ) : Prop where
  ready : p.left.Setup p.right p.table
  works : ∀ i, Force.Heavy.Size (p.heavy i)
  panel : ∀ i, let z := p.region i
    Prefix z.a z.c z.d z.N (p.heavy i)
  sides : ∀ i, let z := p.region i
    Sides z.a z.c z.d z.N (p.left.pool i) (p.right.pool i)
  size : ∀ i, p.size i ≤ (p.region i).N
  slots : ∀ i, (p.region i).Allocated δ (p.left.pool i).n (p.right.pool i).n
    (p.left.price i) (p.right.price i)

structure Handling (δ : ℝ) : Prop where
  start : Paid F p.arg p.heavy (p.localTime δ)
  prepare : Paid F (fun i => (p.arg i,(p.heavy i).run))
    (p.left.input p.right p.table p.size p.pin p.tags) (p.localTime δ)
  finish : Paid F (fun i => (p.arg i,p.ans i)) p.val (p.localTime δ)
  tip : Paid F p.terminal p.result (fun _ => 1)
  mass : Paid F p.arg (fun i => (p.region i).m) (fun i => (p.region i).time δ)
  kind : Fixed F p.kind
  node : ∀ i, p.kind (p.arg i) = true
  leaf : ∀ k, p.kind (p.terminal k) = false
  emptyL : Fixed F (fun _ : Pool F × X => p.left.emptyId)
  emptyR : Fixed F (fun _ : Pool F × A => p.right.emptyId)

structure Routes (δ : ℝ) : Prop where
  left : p.left.Children (Set.range (Sum.elim (p.row δ) p.leaf)) p.step
  right : p.right.Children (Set.range (Sum.elim (p.row δ) p.leaf)) p.step

end Plan

end

/-! The two-gate algorithm, substitution callbacks and terminal cofactor are charged in a single run of the compiled recursive procedure. -/
namespace Plan
variable {p : Plan F X A Y U V J K}
    (h : 0 < δ) (s : p.Shape δ) (w : p.Handling δ) (g : p.Routes δ)

section

include h s w

theorem stage :
    p.left.Stage p.right p.table p.size p.pin p.tags (9/4+δ)
      (p.row δ) p.step (p.localTime δ) := by
  refine ⟨s.ready,?_,w.finish,?_,?_,?_⟩
  · have r := (Force.Heavy.paid h p.heavy s.works).mono (U:=p.localTime δ)
      (fun i => (p.region i).pass h (s.panel i))
    exact (Paid.input.pair (w.start.seq r)).seq w.prepare
  · intro i
    have v := own_bound (u:=p.size) (L:=p.left) (R:=p.right) h
      (p.region i).localBox i (s.sides i) (s.ready i).pos (s.size i)
    change _ ≤ 320*(p.region i).cost δ at v
    change _ ≤ 8000*(p.region i).cost δ
    linarith only [v,(p.region i).pos h]
  · intro i
    exact (p.region i).inner (s.sides i).small
  · intro i
    refine (p.region i).paid h ?_ (s.slots i)
    change (p.left.pool i).n + (p.right.pool i).n ≤ _
    rw [(s.sides i).same]
    have t := (s.sides i).small
    omega

include g

theorem assembled :
    p.left.Tree p.right p.table p.size p.pin p.tags (9/4+δ)
      (p.row δ) p.step (p.localTime δ) p.leaf p.kind :=
  ⟨stage h s w,w.kind,w.node,w.leaf,fun _ => le_rfl,w.tip,w.emptyL,w.emptyR,g.left,g.right⟩

theorem paid (x : Blank F X) (a : Blank F A) (y : Blank F Y)
    (u : Blank F U) (v : Blank F V) :
    Paid F p.arg p.val (p.budget δ) := by
  have e := assembled h s w g
  have b : Budget fun i => (p.region i).time δ := fun i => (p.region i).time_pos h
  have z := w.mass.thenFixed (fixed_fuel Fixed.var) b
  have t : Paid F p.arg p.val (fun i => (p.region i).time δ) :=
    (Paid.input.pair z).seq (e.paid (square_product F δ h) (by linarith)
      x a y u v (fun i : J => Sum.inl i) (fun i => fuel (p.region i).m)
      (fun i => (p.region i).depth))
  obtain ⟨k,q⟩ := exists_nat_gt (constantFor δ)
  apply t.grow k
  intro i
  exact ((p.region i).bound h).trans (mul_le_mul_of_nonneg_right q.le
    (zero_le_one.trans (target_one h (mass_pos _) (width_pos _))))

end

/-! Uniform operation count for hierarchies with the specified layout and descent. This theorem contains no assumption of a paid recursive child oracle. -/
section

def Realized (p : Plan F X A Y U V J K) (i : J) (v : V) :=
  Force.Heavy.Good (p.heavy i) (p.heavy i).run ∧
  Requests.Returned (p.left.pool i) (p.right.pool i) (p.table i) (p.size i) (p.pin i)
    (p.tags i) p.left.emptyId p.right.emptyId (p.left.get i) (p.right.get i) (p.ans i) ∧
  v = p.output i (p.ans i)

include h s

theorem realized (i : J) : p.Realized i (p.val i) := by
  have q := s.ready.solved (square_product F δ h) (by linarith) i
  refine ⟨Force.Heavy.good _,⟨q,?_⟩,rfl⟩
  intro B H I _ _ _ c D R G b U W e pin z f A' Q g u w d m i' t j' s'
  dsimp only [ans,Requests.answer]
  rw [← u]
  exact Channels.real w q d m i' t j' s'

include w g

theorem program (x : Blank F X) (a : Blank F A) (y : Blank F Y)
    (u : Blank F U) (v : Blank F V) :
    ∃ (c : Code F U V) (C : ℕ), ∀ i, ∃! b : V × ℕ,
      Returns c (p.arg i) b.1 b.2 ∧ p.Realized i b.1 ∧
        (b.2:ℝ) ≤ C*target δ (p.region i).m (p.region i).N := by
  obtain ⟨c,C,b⟩ := paid h s w g x a y u v
  refine ⟨c,C,fun i => ⟨c.run _,⟨rfl,?_,(b i).2⟩,fun _ k => k.1.symm⟩⟩
  rw [(b i).1]
  exact realized h s i

end

end Plan

end

/-! Record passed at each recursive descent. A terminal pair is decoded from two indices with constant work on two individual array cells. -/
namespace Labels
variable {W : Type} [DecidableEq F] {J K : Type*}

section

abbrev Name (W : Type) := (ℕ × ℕ) × (Bool × ℕ × ℕ) × W
abbrev Raw (F W : Type) := Name W × Mem F
abbrev Return (F : Type) := Pool.Bundle F IDs

def branch (a : Raw F W) := a.1.2.1.1
def initial (a : Raw F W) := a.1.1.1
def count (a : Raw F W) := a.1.1.2

def terminal (a : Raw F W) : Return F :=
  let i := a.1.2.1.2.2
  (0,store (fun _ => 0) i (1 / a.2 i),store noneChosen a.1.2.1.2.1 true)

def visit (a : Requests.Probe F (Mem (Name W))) : Raw F W := (a.1 a.2.1,a.2.2)

def answer (p n : ℕ) (a : Requests.Answer F IDs) : Return F :=
  (a.2.1,a.2.2,collect p n a.1)

def nameBlank (w : Blank F W) : Blank F (Name W) :=
  .pair (.pair .nat .nat) (.pair (.pair .bit (.pair .nat .nat)) w)

def valBlank : Blank F (Return F) :=
  .pair .nil (.pair (.mem .nil) (.mem .bit))

theorem fixed_visit : Fixed F (@visit F W) :=
  (Fixed.left.get Fixed.right.fst).pair Fixed.right.snd

theorem fixed_terminal : Fixed F (@terminal F _ W) := by
  have x := Fixed.var (F:=F) (X:=Raw F W)
  have j := x.fst.snd.fst.snd
  exact (Fixed.lit 0).pair (((Fixed.lit 0).empty.put j.snd
    ((Fixed.lit 1).div (x.snd.get j.snd))).pair
    ((Fixed.bit false).empty.put j.fst (.bit true)))

omit [DecidableEq F] in
theorem terminal_value {a : Raw F W} {p N : ℕ}
    (i : Fin p) (j : Fin N) (u : a.1.2.1.2.1 = i.val) (v : a.1.2.1.2.2 = j.val) :
    chosen p (terminal a).2.2 = {i} ∧
      atN N (terminal a).2.1 = ((atN N a.2 j)⁻¹ • Skew.axis F j) := by
  simp only [terminal,u,v,one_div]
  refine ⟨chosen_single i,?_⟩
  funext k
  by_cases r : k = j
  · subst k; simp [atN,Skew.axis]
  · simp [atN,store,Skew.axis,r,show k.val ≠ j.val from fun e => r (Fin.ext e)]

end

/-! The only data sent to a physical child are its record at the selected slot and the test vector. The caller accepts its actual bundle, including the mask. -/
section

abbrev Menu (F W : Type) [Field F] (J : Type*) :=
  Requests F (Mem (Name W)) IDs J

abbrev Run (F W : Type) [Field F] [DecidableEq F] (J K : Type*) :=
  Plan F (Mem (Name W)) (Mem (Name W)) IDs (Raw F W) (Return F) J K

variable (p : Run F W J K)

def Sends (δ : ℝ) (q : Menu F W J) :=
  ∀ c : q.batch.Call, q.live c →
    ∃ i, let b := Sum.elim (p.row δ) p.leaf i
         b.arg = visit (q.askChild c) ∧ b.val = q.received c ∧
         b.height < p.step c.i ∧ b.time ≤ q.price c.i c.j

theorem children {q : Menu F W J} (w : ∀ i, (q.pool i).n ≤ (q.pool i).t)
    (r : Sends p δ q) :
    q.Children (Set.range (Sum.elim (p.row δ) p.leaf)) p.step := by
  let U := {c // q.live c}
  choose f h using fun c : U => r c.val c.property
  let k := fun c : U => Sum.elim (p.row δ) p.leaf (f c)
  have b := (Requests.frame_ok w).pull (fun c : U => c.val)
  refine ⟨k,fun c => ⟨⟨f c,rfl⟩,(h c).2.2⟩,?_,?_⟩
  · exact (fixed_visit.paid _ b).congr (fun c => (h c).1.symm)
  exact Paid.input.snd.congr (fun c => (h c).2.1)

structure Layout (δ : ℝ) : Prop where
  shape : p.Shape δ
  emptyL : p.left.emptyId = noneChosen
  emptyR : p.right.emptyId = noneChosen
  m : ∀ i, initial (p.arg i) = (p.region i).m
  labels : ∀ i, count (p.arg i) ≤ (p.region i).N
  out : ∀ i, p.val i = answer (count (p.arg i)) (p.left.pool i).n (p.ans i)
  kind : p.kind = branch
  parent : ∀ i, branch (p.arg i) = true
  child : ∀ i, branch (p.terminal i) = false
  tip : ∀ i, terminal (p.terminal i) = p.result i
  left : Sends p δ p.left
  right : Sends p δ p.right
  start : Paid F p.arg p.heavy (p.localTime δ)
  prepare : Paid F (fun i => (p.arg i,(p.heavy i).run))
    (p.left.input p.right p.table p.size p.pin p.tags) (p.localTime δ)

theorem Layout.routes {p : Run F W J K} (l : Layout p δ) : p.Routes δ :=
  ⟨children p (fun i => (l.shape.ready i).lt) l.left,
   children p (fun i => (l.shape.ready i).rt) l.right⟩

end

end Labels

end NR53.Recovery
