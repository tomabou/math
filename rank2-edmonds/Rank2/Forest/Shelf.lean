import Rank2.Forest.Reserve
import Rank2.Forest.GroupArchive

/-! Exterior checks accept one supplementary bank per component.
The banks may come from incremental updates or fresh rectangular
products, depending on the size regime. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Circuit Space
open scoped Classical

structure Shelf (A : Wire) (m : ℕ) where
  keys : Type
  finite : Fintype keys
  column : keys → Line m
  order : keys → ℕ
  bank : Bank A (Line m) keys

attribute [instance] Shelf.finite

variable {m p d w h t : ℕ} {K I J : Type} [Field K] [Fintype I] [DecidableEq I]
    {Y O : Memory m p} {C C₀ : Mid m K} {R R₀ : EntryTable m p K}
    {v u : Probe p K} {e : I → Line m} {j : Y.forest.Chosen}
    {A : Wire} {g : Gauge K} {x : A K} {s : Sight A Y}
    {H : Tracks O Y} {a : Archive O} {F : Matrix J (Line m) K}
    {U : Matrix I (Line m) K} {r : Shelf A m}

structure Shelf.Valid [DecidableEq K] (r : Shelf A m) (g : Gauge K) (x : A K)
    (M : Mid m K) (B : Support m) (e : I → Line m) (U : Matrix I (Line m) K)
    (d t : ℕ) : Prop where
  bound : Fintype.card r.keys ≤ Fintype.card I
  hits : Space.Hits (supplement (Space.block B) e U) r.column
  read : Restricted g r.bank x M B r.column d t

namespace Reserve

theorem complete {T : Type} [Fintype T] {f : T → Line m}
    (hr : Reserve H a C₀ R₀ C R v u F U e) (hy : Y.Prepared C R v)
    (hn : a.Absorbed H j.val)
    (hf : Space.Hits (supplement (Space.block (Y.forest.set j)) e U) f)
    (he : (cut (Space.block (Y.forest.set j))
      (Y.forest.crossTable C (R*v) j)).submatrix id (Sum.elim e f) = 0) :
    Y.forest.exteriorTable C (R*v) j = 0 := by
  have hm := hr.archive.third hr.space hr.aligned hr.origin hy hn
  refine (hy.valid.third_pivots j hm hr.reduced hf).mpr ⟨?_,?_⟩
  · exact Matrix.ext fun i k => congrArg (fun M => M i (Sum.inl k)) he
  · exact Matrix.ext fun i k => congrArg (fun M => M i (Sum.inr k)) he

variable [DecidableEq K] {z : Bank A (Line m) I} {b : Bank A (Line m) Unit}

def inspect (H : Tracks O Y) (a : Archive O) (s : Sight A Y)
    (e : I → Line m) (b : Bank A (Line m) Unit) (z : Bank A (Line m) I)
    (j : Y.forest.Chosen) (r : Shelf A m) (t : Option (a.External H j.val)) :
    Select A (Option (Ray m p)) :=
  match t with
  | none => s.searchRay j (Sum.elim e r.column) (roll e r.order) b (fun i => Sum.elim (z i) (r.bank i))
  | some v => .label (some (Archive.ray v))

theorem inspected {v₀ : Option (a.External H j.val)} (hr : Reserve H a C₀ R₀ C R v u F U e)
    (hs : s.Ready g x C R v u w h) (hb : Delivers g b x (R*v) d t)
    (hz : Delivers g z x ((C*Y.forest.Q C (R*v)).submatrix id e) d t)
    (hf : r.Valid g x (C*Y.forest.Q C (R*v)) (Y.forest.set j) e U d t)
    (hv : v₀ = none → a.Absorbed H j.val) :
    Selects g (inspect H a s e b z j r v₀) x (Sight.RayCheck C R v u j)
      (Sight.thirdCost m w d (count (Y.forest.set j)) (2*Fintype.card I))
      (max (4*t+7) (Sight.peak h)) := by
  cases v₀ with
  | none =>
    have he := hr.complete hs.prepared (hv rfl) hf.hits
    have hj := (Delivers.restrict (B := Y.forest.set j) hz).join hf.read
    have hn : Fintype.card (I ⊕ r.keys) ≤ 2 * Fintype.card I := by
      rw [Fintype.card_sum,two_mul]
      exact Nat.add_le_add_left hf.bound _
    exact (hs.rays (order:=roll e r.order) hb hj he).weaken
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn)) _) le_rfl
  | some v => exact Selects.label (hr.valid.exterior hr.origin v)

end Reserve
end Rank2.Forest
