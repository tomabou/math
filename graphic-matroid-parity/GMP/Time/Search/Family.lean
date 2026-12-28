import GMP.Time.Search.Registration

/-!
# The cut forest and the exposed part of a block

Leaves of the forest are individual vertices. A block has at most
two exposed members, its own name and a port. The port is absent for
a singleton, is the other leaf for an ordinary discovered pair, and
is the latest cut of a blossom. This description keeps identity and
time separate when the same bud is reused.
-/

namespace GMP.Search.Cuts

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb Change

inductive Token (V : Type)
  | raw (v : V)
  | wall (i : ℕ)
  deriving DecidableEq

structure Wall (V : Type) where
  members : Finset V
  bud : V
  tip : V
  round : ℕ

structure Family (V : Type) where
  size : ℕ
  row : ℕ → Wall V
  port : V → Option (Token V)
  parent : Token V → Option ℕ

namespace Family

variable {V : Type} {f : Family V} {t : State V Bit} {p : Token V} {x z b : V} {i j : ℕ}

def support (f : Family V) : Token V → Finset V
  | .raw z => {z}
  | .wall i => (f.row i).members

def active (f : Family V) : Token V → Prop
  | .raw _ => True
  | .wall i => i < f.size

def above (f : Family V) (p : Token V) (j : ℕ) :=
  f.support p ⊆ (f.row j).members ∧ p ≠ .wall j

def At (f : Family V) (b : V) (p : Token V) := p = .raw b ∨ f.port b = some p

def Exposed (f : Family V) (b : V) (p : Token V) :=
  f.active p ∧ f.parent p = Option.none ∧ f.At b p

variable [Fintype V] [DecidableEq V]

structure Ports (f : Family V) (t : State V Bit) : Prop where
  seed : ∀ b, t.block b = b → f.parent (.raw b) = Option.none
  idle : ∀ b, t.block b = b → f.port b = Option.none → Single t b
  endpoint : ∀ b, t.block b = b → ∀ p, f.port b = some p →
    f.active p ∧ f.parent p = Option.none ∧ f.support p = region t b
  all : ∀ p, f.active p → f.parent p = Option.none → ∃ b, t.block b = b ∧ f.At b p

structure Sound (f : Family V) (t : State V Bit) : Prop extends Ports f t where
  range : ∀ H, H ∈ t.cuts ↔ ∃ i < f.size, (f.row i).members = H
  records : ∀ i < f.size, (f.row i).round = t.tick (f.row i).members ∧
    ((f.row i).tip,(f.row i).bud) ∈ t.dummy ∧
    (f.row i).tip ∈ (f.row i).members ∧ (f.row i).bud ∉ (f.row i).members
  external : ∀ b, t.block b = b → ∀ i, f.port b = some (.wall i) → (f.row i).bud = b
  localAt : ∀ i < f.size, ∃ b, t.block b = b ∧ (f.row i).members ⊆ region t b
  below : ∀ p, f.active p → ∀ i, f.parent p = some i → i < f.size ∧ f.above p i
  least : ∀ p, f.active p → ∀ i < f.size, f.above p i →
    ∃ j, f.parent p = some j ∧ (f.row j).members ⊆ (f.row i).members
  order : ∀ i < f.size, ∀ j < f.size, i ≠ j → (f.row i).members ⊆ (f.row j).members → i < j

namespace Sound

variable (a : Sound f t)
include a

theorem member (hi : i < f.size) : (f.row i).members ∈ t.cuts :=
  (a.range _).mpr ⟨i,hi,rfl⟩

theorem nonempty (h : f.active p) : (f.support p).Nonempty := by
  cases p with
  | raw z => exact ⟨z,Finset.mem_singleton_self _⟩
  | wall i => exact ⟨_,(a.records i h).2.2.1⟩

theorem loose (self : t.block b = b) (atB : f.At b p) :
    f.active p ∧ f.parent p = Option.none ∧ ∀ z ∈ f.support p, t.block z = b := by
  rcases atB with rfl|e
  · exact ⟨True.intro,a.seed _ self,fun z m => (Finset.mem_singleton.mp m).symm ▸ self⟩
  obtain ⟨on,no,eq⟩ := a.endpoint _ self _ e
  rw [eq]
  exact ⟨on,no,fun _ h => (mem_region.mp h).1⟩

theorem outside (self : t.block b = b) (i : ℕ) (hi : i < f.size) :
    b ∉ (f.row i).members := by
  obtain ⟨u,_,sub⟩ := a.localAt i hi
  intro h
  obtain ⟨e,n⟩ := mem_region.mp (sub h)
  exact n (self.symm.trans e)

theorem distinct (hi : i < f.size) (hj : j < f.size)
    (eq : (f.row i).members = (f.row j).members) : i = j := by
  by_contra ne
  exact (a.order _ hi _ hj ne eq.subset).not_ge (a.order _ hj _ hi (Ne.symm ne) eq.symm.subset).le

theorem later (hi : i < f.size) (e : f.parent (.wall i) = some j) : i < j := by
  obtain ⟨hj,sub,ne⟩ := a.below (.wall i) hi _ e
  exact a.order _ hi _ hj (fun v => ne (congrArg Token.wall v)) sub

theorem port_none (self : t.block b = b) (h : Single t b) : f.port b = Option.none := by
  cases e : f.port b
  · rfl
  obtain ⟨valid,_,sub⟩ := a.endpoint _ self _ e
  obtain ⟨z,mem⟩ := a.nonempty valid
  obtain ⟨same,ne⟩ := mem_region.mp (sub ▸ mem)
  exact (ne (h _ same)).elim

theorem port_wall (self : t.block b = b) (h : Multiple t b) :
    ∃ i, f.port b = some (.wall i) := by
  obtain ⟨x,hx,y,hy,ne⟩ := h
  cases e : f.port b with
  | none => exact ((mem_region.mp hx).2 (a.idle _ self e _ (mem_region.mp hx).1)).elim
  | some p =>
    cases p with
    | wall i => exact ⟨i,rfl⟩
    | raw z =>
      have eq : ({z} : Finset V) = region t b := (a.endpoint _ self _ e).2.2
      rw [← eq,Finset.mem_singleton] at hx hy
      exact (ne (hx.trans hy.symm)).elim

end Sound
end Family
end GMP.Search.Cuts
