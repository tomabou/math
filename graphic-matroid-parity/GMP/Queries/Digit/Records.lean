import GMP.Structures.GroupBy
import GMP.Structures.Neighbors
import GMP.Queries.Digit.Stage

/-!
# Bounded records in the dynamic digit reduction

The location of the concatenation of two records is the location of
the first. Locations can therefore be reused at every stage without
sorting or a search for an unused name. For a fixed number of stages
the label of a record is a fixed tuple, never an input-length vector.
-/

namespace GMP.Queries.Digit.Dynamic

open GMP.Structures GMP.Structures.Mutations GMP.Structures.GroupBy

abbrev Row (A : Type) := ℕ × ℕ × ℕ × A

variable {A R : Type} {F j N M B : ℕ} {xs : List (Row A)}

def slot (x : Row A) := x.1
def name (F unit : ℕ) (x : Row A) := x.2.1 * F + x.2.2.1 / unit % F

def tie (x y : Row A) : Row (A × A) :=
  (x.1,x.2.2.1,y.2.2.1,x.2.2.2,y.2.2.2)

def render (f : A → List R) (x : Row A) : Walk R :=
  ⟨x.2.1,x.2.2.1,f x.2.2.2⟩

def both (f : A → List R) (z : A × A) : List R :=
  (f z.1).reverse ++ f z.2

theorem render_tie (f : A → List R) (x y : Row A) :
    render (both f) (tie x y) = join (render f x) (render f y) := rfl

def heads : List (Row A) → Multiset (Row A)
  | [] => 0
  | a::_ => {a}

def pairs (xs : List (Row A)) : Multiset (Row (A × A)) :=
  List.zipWith tie xs xs.tail

abbrev tips (F j N : ℕ) (xs : List (Row A)) := gather (N*F) (name F (F^j)) heads xs
abbrev next (F j N : ℕ) (xs : List (Row A)) := gather (N*F) (name F (F^j)) pairs xs

structure Legal (M F j N : ℕ) (f : A → List R) (s : Multiset (Row A)) : Prop where
  distinct : (s.map slot).Nodup
  good : ∀ x ∈ s, slot x < M ∧ Level F j N (render f x)

variable {f : A → List R} {s t : Multiset (Row A)} {x : Row A}

theorem Legal.shrink (h : Legal M F j N f s) (e : t ≤ s) : Legal M F j N f t :=
  ⟨Multiset.nodup_of_le (Multiset.map_le_map e) h.distinct,
    fun a ha => h.good a (Multiset.mem_of_le e ha)⟩

theorem Legal.key (h : Legal M F j N f s) (pos : 0 < F) :
    ∀ a ∈ s, name F (F^j) a < N*F :=
  fun a ha => (h.good a ha).2.address pos

theorem heads_le (xs : List (Row A)) : heads xs ≤ (xs : Multiset (Row A)) := by
  cases xs with
  | nil => exact le_rfl
  | cons a s => exact Multiset.singleton_le.mpr (by simp)

@[simp] theorem pairs_nil : pairs ([] : List (Row A)) = 0 := rfl
@[simp] theorem pairs_one (x : Row A) : pairs [x] = 0 := rfl
@[simp] theorem pairs_cons (x y : Row A) (xs : List (Row A)) :
    pairs (x::y::xs) = tie x y ::ₘ pairs (y::xs) := rfl

theorem pairs_le (xs : List (Row A)) :
    (pairs xs).map slot ≤ (xs : Multiset (Row A)).map slot := by
  induction xs with
  | nil => exact le_rfl
  | cons a s ih =>
    cases s with
    | nil => simp
    | cons b t => exact Multiset.cons_le_cons _ ih

theorem pairs_mem {a : Row (A × A)} (h : a ∈ pairs xs) :
    ∃ x ∈ xs, ∃ y ∈ xs, a = tie x y := by
  induction xs with
  | nil => simp at h
  | cons x s ih =>
    cases s with
    | nil => simp at h
    | cons y t =>
      rw [pairs_cons,Multiset.mem_cons] at h
      rcases h with e|e
      · exact ⟨x,by simp,y,by simp,e⟩
      · obtain ⟨a,ha,b,hb,f⟩ := ih e
        exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,f⟩

theorem tips_le (pos : 0 < F) (h : Legal M F j N f (xs : Multiset (Row A))) :
    tips F j N xs ≤ (xs : Multiset (Row A)) := by
  have k := all_items (xs := xs) (h.key pos)
  exact (all_le (fun i _ => heads_le _)).trans_eq k

theorem Legal.heads (h : Legal M F j N f (xs : Multiset (Row A))) (pos : 0 < F) :
    Legal M F j N f (tips F j N xs) := h.shrink (tips_le pos h)

theorem next_mem {a : Row (A × A)} (pos : 0 < F) (f : A → List R)
    (h : a ∈ next F j N xs) : ∃ x ∈ xs, ∃ y ∈ xs,
      a = tie x y ∧ key F j (render f x) = key F j (render f y) := by
  obtain ⟨i,_,hi⟩ := all_mem.mp h
  obtain ⟨x,hx,y,hy,e⟩ := pairs_mem hi
  rw [mem_part] at hx hy
  exact ⟨x,hx.1,y,hy.1,e,addr_eq pos (hx.2.trans hy.2.symm)⟩

theorem Legal.links (h : Legal M F j N f (xs : Multiset (Row A))) (pos : 0 < F) :
    Legal M F (j+1) N (both f) (next F j N xs) := by
  constructor
  · apply Multiset.nodup_of_le _ h.distinct
    have k := congrArg (Multiset.map slot) (all_items (xs := xs) (h.key pos))
    refine le_trans ?_ k.le
    unfold next gather
    rw [all_map,all_map]
    apply all_le
    exact fun _ _ => pairs_le _
  intro a ha
  obtain ⟨x,hx,y,hy,rfl,e⟩ := next_mem pos f ha
  exact ⟨(h.good x hx).1,(h.good x hx).2.step (h.good y hy).2 e⟩

end GMP.Queries.Digit.Dynamic
