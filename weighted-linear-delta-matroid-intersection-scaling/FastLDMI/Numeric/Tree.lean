import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

/-!
# The numerical tree

Each edge has its own stable index, two endpoints and a bit row identifying
the two sides of its cut. Dead indices may remain in the storage. Shape
certificates express the tree properties directly in this representation:
an edge separates its own endpoints and no other edge's endpoints, and the
first incident edge toward any other vertex exists uniquely. These are
proofs, never extra input tables used to make decisions.
-/

namespace FastLDMI.Numeric

open Finset

structure Tree (T V : Type) where
  verts : Finset V
  edges : Finset V
  src : V → V
  dst : V → V
  shade : V → Bool
  side : V → V → Bool
  pos : T → V
  len : V → Nat

namespace Tree

variable {T V : Type} (B : Tree T V)

abbrev touches (v e : V) := B.src e = v ∨ B.dst e = v
abbrev split (e v w : V) := B.side e v ≠ B.side e w

/-- The array invariant is closed under the explicit contraction algorithm. -/
structure Shape : Prop where
  size : B.edges.card + 1 = B.verts.card
  src_mem : ∀ e ∈ B.edges, B.src e ∈ B.verts
  dst_mem : ∀ e ∈ B.edges, B.dst e ∈ B.verts
  placed : ∀ i, B.pos i ∈ B.verts
  colored : ∀ e ∈ B.edges, B.shade (B.src e) ≠ B.shade (B.dst e)
  cuts : ∀ e ∈ B.edges, ∀ f ∈ B.edges, B.split e (B.src f) (B.dst f) ↔ e = f
  route : ∀ v ∈ B.verts, ∀ w ∈ B.verts, v ≠ w →
    ∃! e, e ∈ B.edges ∧ B.touches v e ∧ B.split e v w

variable [DecidableEq V]

def incident (v : V) := B.edges.filter (B.touches v)
def degree (v : V) := (B.incident v).card
def here (U : Finset T) (v : V) := U.filter fun i => B.pos i = v
def number (U : Finset T) (v : V) := (B.here U v).card

@[simp] theorem mem_incident (v e : V) :
    e ∈ B.incident v ↔ e ∈ B.edges ∧ B.touches v e := mem_filter

@[simp] theorem mem_here (U : Finset T) (v : V) (i : T) :
    i ∈ B.here U v ↔ i ∈ U ∧ B.pos i = v := mem_filter

def Reduced (U : Finset T) : Prop :=
  ∀ v ∈ B.verts, B.degree v = 2 → B.number U v ≠ 0

def Positive : Prop := ∀ e ∈ B.edges, 0 < B.len e

def OddCuts (U : Finset T) : Prop :=
  ∀ e ∈ B.edges, 0 < B.len e → (U.filter (fun i => B.side e (B.pos i))).card % 2 = 1

def Parity (U : Finset T) : Prop :=
  ∀ v ∈ B.verts, B.number U v % 2 = B.degree v % 2

namespace Shape

variable {B} (s : B.Shape)

include s

omit [DecidableEq V] in
theorem distinct {e : V} (h : e ∈ B.edges) : B.src e ≠ B.dst e := by
  intro eq
  exact s.colored e h (congrArg B.shade eq)

omit [DecidableEq V] in
theorem other_side {e f : V} (he : e ∈ B.edges) (hf : f ∈ B.edges) (ne : e ≠ f) :
    B.side e (B.src f) = B.side e (B.dst f) := by
  exact Classical.byContradiction fun h => ne ((s.cuts _ he _ hf).mp h)

omit [DecidableEq V] in
theorem nonempty : B.verts.Nonempty := card_pos.mp (s.size ▸ Nat.succ_pos _)

theorem degree_pos {v : V} (many : B.verts.card ≠ 1) (hv : v ∈ B.verts) : 0 < B.degree v := by
  have h : 1 < B.verts.card := by have := s.size; omega
  obtain ⟨w,hw,ne⟩ := exists_mem_ne h v
  obtain ⟨e,⟨a,b,_⟩,_⟩ := s.route _ hv _ hw (Ne.symm ne)
  exact card_pos.mpr ⟨e,(B.mem_incident _ _).mpr ⟨a,b⟩⟩

theorem degree_single {v : V} (one : B.verts.card = 1) : B.degree v = 0 := by
  have h := s.size
  have e : B.edges = ∅ := card_eq_zero.mp (by omega)
  simp [degree,incident,e]

theorem weighted_number (U : Finset T) (d : V → Nat) :
    (∑ v ∈ B.verts, B.number U v * d v) = ∑ i ∈ U, d (B.pos i) := by
  rw [← sum_fiberwise_of_maps_to (s:=U) (g:=B.pos) (t:=B.verts)
    (fun i _ => s.placed i) (fun i => d (B.pos i))]
  apply sum_congr rfl
  intro v _
  have e : (∑ i ∈ B.here U v, d (B.pos i)) = ∑ _ ∈ B.here U v, d v :=
    sum_congr rfl fun i hi => congrArg d ((B.mem_here _ _ _).mp hi).2
  simpa [number,here] using e.symm

theorem sum_number (U : Finset T) : ∑ v ∈ B.verts, B.number U v = U.card := by
  simpa using s.weighted_number U (fun _ => 1)

theorem endpoint_sum (d : V → Nat) (v : V) :
    B.degree v * d v =
      (∑ e ∈ B.edges, if B.src e = v then d v else 0) +
      (∑ e ∈ B.edges, if B.dst e = v then d v else 0) := by
  rw [← sum_add_distrib]
  have h : B.degree v * d v = ∑ _ ∈ B.incident v, d v := by
    simp [degree]
  rw [h,incident,sum_filter]
  apply sum_congr rfl
  intro e he
  have := s.distinct he
  unfold touches
  split_ifs <;> grind

theorem weighted_degree (d : V → Nat) :
    (∑ v ∈ B.verts, B.degree v * d v) =
      ∑ e ∈ B.edges, (d (B.src e) + d (B.dst e)) := by
  simp only [s.endpoint_sum]
  rw [sum_add_distrib,sum_comm,sum_comm (s:=B.verts),← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  rw [sum_ite_eq _ (B.src e) d, sum_ite_eq _ (B.dst e) d,
      if_pos (s.src_mem _ he),if_pos (s.dst_mem _ he)]

theorem sum_degree : ∑ v ∈ B.verts, B.degree v = 2 * B.edges.card := by
  simpa [mul_comm] using s.weighted_degree (fun _ => 1)

end Shape
end Tree
end FastLDMI.Numeric
