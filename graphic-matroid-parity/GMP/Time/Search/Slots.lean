import GMP.Time.Search.Dispatch

/-!
# Rectangles of ordered slots

Grid enumeration occurs only in the refinement proof. The runtime
fuel bound is calculated by multiplication, and the next event is
taken from the changing store.
-/

namespace GMP.Search.Ordered

open UMP.HI Position

variable {K J S V : Type}

def batch (b r : ℕ) (xs : List K) : List (ℕ ×ₗ K) :=
  (List.range r).flatMap (fun a => xs.map (fun x => toLex (b + a,x)))

theorem mem_batch {b r p : ℕ} {x : K} {xs : List K} :
    toLex (p,x) ∈ batch b r xs ↔ b ≤ p ∧ p < b + r ∧ x ∈ xs := by
  simp only [batch,List.mem_flatMap,List.mem_range,List.mem_map,
    EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,y,hx,h,rfl⟩
    exact ⟨by omega,by omega,hx⟩
  · rintro ⟨lo,hi,hx⟩
    exact ⟨p-b,by omega,x,hx,by omega,rfl⟩

theorem sorted_batch [LinearOrder K] (b r : ℕ) {xs : List K} (h : xs.Pairwise (· < ·)) :
    (batch b r xs).Pairwise (· < ·) := by
  unfold batch
  rw [List.pairwise_flatMap]
  constructor
  · intro a _
    rw [List.pairwise_map]
    apply h.imp
    intro x y lt
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,lt⟩)
  · apply List.pairwise_lt_range.imp
    intro a c ac x hx y hy
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hy
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl (Nat.add_lt_add_left ac _))

@[simp] theorem length_batch (b r : ℕ) (xs : List K) :
    (batch b r xs).length = r * xs.length := by
  induction r with
  | zero => simp [batch]
  | succ r ih =>
    unfold batch at *
    simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.length_append,List.length_map,ih,Nat.succ_mul]

theorem scan_map (f : K → S → Result S V) (g : J → K) (xs : List J) (s : S) :
    scan f (xs.map g) s = scan (fun i => f (g i)) xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,scan]
    cases f (g x) s with
    | done t => exact ih t
    | hit => rfl

theorem scan_nat (f : ℕ → S → Result S V) (r : ℕ) (s : S) :
    scan f (List.range r) s = sweep f r s := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ,scan_append,ih,sweep]
    exact congrArg _ (funext (scan_single f r))

theorem scan_batch (f : (ℕ ×ₗ K) → S → Result S V)
    (b r : ℕ) (xs : List K) (s : S) :
    scan f (batch b r xs) s =
    sweep (fun a => scan (fun x => f (toLex (b+a,x))) xs) r s := by
  rw [batch,scan_range]
  congr 2
  funext a t
  exact scan_map _ _ _ _

def rect (r c : ℕ) : List Position := batch 0 r (List.range c)

theorem mem_rect {r c i j : ℕ} : atSlot i j ∈ rect r c ↔ i < r ∧ j < c := by
  simp [rect,atSlot,mem_batch]

theorem sorted_rect (r c : ℕ) : (rect r c).Pairwise (· < ·) :=
  sorted_batch 0 r List.pairwise_lt_range

@[simp] theorem length_rect (r c : ℕ) : (rect r c).length = r * c := by
  simp [rect]

theorem scan_rect (f : Position → S → Result S V) (r c : ℕ) (s : S) :
    scan f (rect r c) s = sweep (fun i => sweep (fun j => f (atSlot i j)) c) r s := by
  rw [rect,scan_batch]
  congr 2
  funext i t
  simp only [Nat.zero_add,scan_nat,atSlot]

end GMP.Search.Ordered
