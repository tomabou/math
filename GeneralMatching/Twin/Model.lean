import GeneralMatching.Param.Prices
import GeneralMatching.Param.Signs
import GeneralMatching.Data.Supply

/-!
補題 4. 各変数を正負二点で表す。単項制約 -z ≤ 0 は -z-z ≤ 0
と書くことで、ゼロ専用の頂点を置かず二項制約と同じ構成にする。
-/
namespace GM
open WM WM.Machine WM.Machine.Code
open Directed (Arc Arcs Weight Price)
open WM.Flow (Changes)
open Finset
noncomputable section

abbrev Money := Lex Weight

def halves (w : Weight) : Weight := (w.1/2,w.2/2)

theorem double_half (w : Weight) : halves w + halves w = w := by
  ext <;> simp [halves]

theorem twice_le {x y : Money} : x+x ≤ y+y ↔ x ≤ y := by
  exact ⟨fun h => le_of_not_gt fun gt => h.not_gt (add_lt_add gt gt),fun h => add_le_add h h⟩

namespace Twin

abbrev Lit := ℕ × Bool
abbrev Clause := ℕ × Lit × Lit × Weight
abbrev Clauses := List Clause
abbrev Objective := List (ℕ × ℝ)

def flip (i : Lit) : Lit := (i.1,!i.2)
def plus (i : ℕ) : Lit := (i,false)
def minus (i : ℕ) : Lit := (i,true)
def index (i : Lit) := 2*i.1 + if i.2 then 1 else 0
def lhs (i : Clause) := i.2.1
def rhs (i : Clause) := i.2.2.1
def bound (i : Clause) := i.2.2.2

def raw (p : Price) (i : ℕ) := halves (p (index (plus i)) - p (index (minus i)))
def project (p : Price) (i : ℕ) : Money := toLex (raw p i)
def signed {V : Type} [Neg V] (z : ℕ → V) (i : Lit) : V :=
  if i.2 then -z i.1 else z i.1
def eval {V : Type} [AddGroup V] (z : ℕ → V) (c : Clause) : V :=
  signed z (lhs c) + signed z (rhs c)
def Valid (l : Clauses) (z : ℕ → Money) := ∀ i ∈ l, eval z i ≤ toLex (bound i)
def aim (d : Objective) (z : ℕ → ℝ) := Flow.effect z d
def Bounded (d : Objective) (l : Clauses) :=
  ∀ z : ℕ → ℝ, (∀ i ∈ l, eval z i ≤ 0) → aim d z ≤ 0

def left (i : Clause) : Arc := (2*i.1,index (lhs i),index (flip (rhs i)),bound i)
def right (i : Clause) : Arc := (2*i.1+1,index (rhs i),index (flip (lhs i)),bound i)
def arcs (l : Clauses) : Arcs := l.map left ++ l.map right
def ledger (d : Objective) : Ledger := d.map fun i => (index (plus i.1),index (minus i.1),i.2)
def supply (d : Objective) : Changes := charges (ledger d)

structure Shape (q : ℕ) (d : Objective) (l : Clauses) : Prop where
  positive : 0 < q
  labels : (l.map Prod.fst).Nodup
  clause : ∀ i ∈ l, i.1 < q ∧ (lhs i).1 < q ∧ (rhs i).1 < q ∧ lhs i ≠ flip (rhs i)
  nonneg : ∀ i ∈ l, 0 ≤ toLex (bound i)
  count : l.length ≤ q
  size : d.length ≤ q
  objective : ∀ i ∈ d, i.1 < q ∧ |i.2| ≤ q ∧ ∃ k : ℤ, i.2 = (k:ℝ)
  bounded : Bounded d l

variable {l : Clauses} {d : Objective} {q : ℕ} {i j : Lit} {a : Clause}

theorem index_injective : Function.Injective index := by
  rintro ⟨v,_|_⟩ ⟨u,_|_⟩ h <;> simp [index] at h ⊢ <;> omega

theorem index_lt (e : i.1 < q) : index i < 2*q := by unfold index; split <;> omega
@[simp] theorem flip_flip (i : Lit) : flip (flip i) = i := by simp [flip]

theorem mem_arcs {e : Arc} :
    e ∈ arcs l ↔ (∃ i ∈ l, left i = e) ∨ ∃ i ∈ l, right i = e := by simp [arcs]

theorem left_mem (h : a ∈ l) : left a ∈ arcs l := mem_arcs.mpr (.inl ⟨_,h,rfl⟩)
theorem right_mem (h : a ∈ l) : right a ∈ arcs l := mem_arcs.mpr (.inr ⟨_,h,rfl⟩)

theorem Shape.numbered (h : Shape q d l) : ((arcs l).map number).Nodup := by
  rw [arcs,List.map_append,List.map_map,List.map_map]
  apply List.Nodup.append _ _ _
  · exact List.Nodup.map_on (fun i hi j hj e =>
      List.inj_on_of_nodup_map h.labels hi hj (by change 2*i.1 = 2*j.1 at e; omega)) (h.labels.of_map _)
  · exact List.Nodup.map_on (fun i hi j hj e =>
      List.inj_on_of_nodup_map h.labels hi hj (by change 2*i.1+1 = 2*j.1+1 at e; omega)) (h.labels.of_map _)
  · intro i hi hj
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,_,eq⟩ := List.mem_map.mp hj
    change 2*v.1+1 = 2*u.1 at eq; omega

theorem Shape.arcs (h : Shape q d l) : Directed.Shape (2*q) (Twin.arcs l) := by
  refine ⟨h.numbered,?_,by simp only [Twin.arcs,List.length_append,List.length_map]; have := h.count; omega⟩
  intro e he
  rcases mem_arcs.mp he with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · obtain ⟨hn,ha,hb,ne⟩ := h.clause i hi
    exact ⟨show 2*i.1 < 2*q by omega,index_lt ha,index_lt (i:=flip (rhs i)) hb,
      fun eq => ne (index_injective eq)⟩
  · obtain ⟨hn,ha,hb,ne⟩ := h.clause i hi
    exact ⟨show 2*i.1+1 < 2*q by omega,index_lt hb,index_lt (i:=flip (lhs i)) ha,fun eq =>
      ne (by rw [show rhs i = _ from index_injective eq,flip_flip])⟩

end Twin
end
end GM
