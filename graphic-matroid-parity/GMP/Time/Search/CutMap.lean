import GMP.Time.Search.Lump

/-!
# Recovering a registration mask from old names

The same equivalence gives the parent update, the position of each
subsumed block, and the domain of the new recorded cut.
-/

namespace GMP.Search.Change

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb

variable {n m k : ℕ} {x y g z b : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {c : Config (Node n m)} {f : Fork (Node n m)} {mask : Node n m → Bool}

structure CutMap (t w : State (Node n m) Bit) (d : Plan) (xs : List (Node n m))
    (b : Node n m) (mask : Node n m → Bool) : Prop where
  target : (seed d).1 = num b
  fixed : t.block b = b
  extra : b ∉ xs
  domain : ∀ z, mask z = true ↔ t.block z = b ∨ t.block z ∈ xs
  block : ∀ z, w.block z = if mask z then b else t.block z
  head : num (w.parent b) =
    if d.anchor ≠ 0 then d.anchor else num (t.parent b)
  tail : ∀ z, mask z = false → w.parent z = t.parent z

theorem CutMap.of_mask (h : CutMap t w d xs b mask) (ord : c.BlockOrder t) : Lump t w d xs b := by
  refine ⟨h.target,h.fixed,h.extra,?_,?_⟩
  · intro z
    rw [h.block]
    by_cases a : mask z = true
    · rw [ite_eq_left a,ite_eq_left ((h.domain z).mp a)]
    rw [ite_eq_right a,ite_eq_right ((h.domain z).not.mp a)]
  intro z
  unfold up
  rw [h.block]
  cases hz : mask z with
  | false =>
    have out : ¬ (t.block z = b ∨ t.block z ∈ xs) :=
      (h.domain z).not.mp (by simp [hz])
    have ot : mask (t.block z) = false := Bool.eq_false_iff.mpr (by
      apply (h.domain _).not.mpr; rw [ord.fixed]; exact out)
    simp [h.tail _ ot,show t.block z ≠ b from fun e => out (.inl e)]
  | true => simpa using h.head

theorem CutMap.whole (h : CutMap t w d xs b mask) (eq : t.block x = t.block y) :
    mask x = mask y := by
  apply Bool.eq_iff_iff.mpr
  rw [h.domain,h.domain,eq]

theorem CutMap.incoming (h : CutMap t w d xs b mask) (names : Config.BudNames t)
    (r : Roll.Roster c t w xs live) (hz : z ∈ xs) :
    mask z = true ∧ z ≠ b := by
  rw [h.domain,names.waiting _ ((r.exactNew _).mp hz).2]
  exact ⟨.inr hz,fun e => h.extra (e ▸ hz)⟩

end GMP.Search.Change
