import FastLDMI.HI.Prices

/-!
# Price preservation during a round

Old endpoints keep their prices even when an entrance becomes a label.
Each changed inner row had the same price as the retired endpoint and
had no earlier cut. These are exactly the hypotheses of Safe.insert.
-/
namespace FastLDMI.HI
open LDMI Finset Ledger
variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] {B C : Board T I R K} {d : ℕ}
    {e a i x c f g u v : V T I R} {H P Q X : Finset (V T I R)}
    {L : Ledger (V T I R)} {j : R} {k : I}

namespace Event
variable (s : Event B d C H e a)
include s

theorem parent_old : a ∈ B.active := by
  cases s with
  | discover h => exact h.live
  | merge h n => exact (h.forest.outer _ (h.inherited n).1).parent
  | tie h => exact h.fork.left.start

theorem ordinary_price (off : ∀ j ∈ C.used, j ∉ B.used → x ≠ bud j ∧ x ≠ tip j) :
    C.base d x = B.base d x := by
  by_cases m : x ∈ B.assigned
  · exact s.assigned_price m
  by_cases k : x ∈ H
  · cases s with
    | @discover l c g u j h t =>
      obtain ⟨p,q⟩ := off j (mem_insert_self ..) t
      have k' := (mem_insert.mp ((mem_insert.mp k).resolve_left p)).resolve_left q
      rw [Board.base_label ((h.double_layout t).assignedX k'),
        h.old.unknown (disjoint_left.mp h.fresh k'),h.double_step k',h.odd]
      omega
    | @merge u v c g P Q h n sm =>
      by_cases eq : x = B.owner c
      · subst x
        have cl := h.flat_claim n
        have lab := (h.inherited n).1
        have old := h.forest.live (h.forest.outer _ lab).parent
        rw [Board.base_head cl.enters,cl.name,Board.base_head lab,
          (h.flat_layout n sm).oldlevel _ old]
      exact (h.flat_publication n sm).switched ((h.inside_flat n k eq).resolve_left m)
    | @tie u v c P Q j f h t hf pf sm =>
      obtain ⟨p,q⟩ := off j (mem_insert_self ..) t
      exact (h.tie_publication t hf pf sm).switched ((h.inside_tied k p m).resolve_left q)
  exact s.outside_price k

variable (old : Canopy B d) (history : History B L d)
    (safe : Safe B.matrix B.used (cuts L) (B.price L d) d)
include old history safe

theorem insert_safe (eq : e = bud j) (used : C.used = insert j B.used)
    (fresh : j ∉ B.used) (patch : Sparse B C P X (bud j) (tip j) a g)
    (plain : ∀ z ∈ P, Edge B.matrix a z →
      B.price L d z = (d : ℤ) - 2 * B.level a ∧ Clear (cuts L) z) :
    Safe C.matrix C.used (cuts (add L H e)) (C.price (add L H e) d) d := by
  have pivot := (plain _ patch.ins.inner patch.ins.cross).1
  have next := safe.insert fresh patch.ins
    (fun i hi hit => ⟨(plain i hi hit).1.trans pivot.symm,(plain i hi hit).2⟩)
  rw [← patch.table,← used] at next
  refine next.congr (s.archive old history.toAtlas).cuts_proper (fun _ _ => dist_add ..) ?_
  funext i
  obtain ⟨cb,cr⟩ := safe.fresh fresh
  have level := s.advance.level a (old.live s.parent_old)
  by_cases b : i = bud j
  · subst i
    have m : bud j ∈ C.heads := eq ▸ s.claim.enters
    rw [Board.price,charge_add,cb.charge_zero,Board.base_head m,
      show C.parent (bud j) = a by rw [← eq,s.claim.name],
      level,add_zero,revised,if_pos rfl,pivot]
  by_cases r : i = tip j
  · subst i
    have lab := (s.forest.tips j (by rw [used]; exact mem_insert_self ..)).1
    rw [Board.price,charge_add,cr.charge_zero,Board.base_label lab,
      s.new_tip old eq.symm,level,add_zero,revised,if_neg b,if_pos rfl,pivot]
    omega
  rw [revised_old b r,Board.price,Board.price,charge_add,s.ordinary_price]
  intro k m n
  rw [used] at m
  rw [(mem_insert.mp m).resolve_right n]
  exact ⟨b,r⟩

theorem safe_add : Safe C.matrix C.used (cuts (add L H e)) (C.price (add L H e) d) d := by
  have whole := s
  cases s with
  | discover h f =>
    refine whole.insert_safe old history safe rfl rfl f (h.double_raised f).patch ?_
    intro x m _
    have no := disjoint_left.mp h.fresh m
    have n := disjoint_right.mp h.unused m
    rw [history.free_price old.toForest n,old.unknown no,h.odd]
    exact ⟨by omega,history.clear old.toForest n⟩
  | merge h n sm =>
    have good := (whole.archive old history.toAtlas).cuts_proper
    refine safe.congr good (fun _ _ => dist_add ..) ?_
    funext x
    rw [Board.price,Board.price,charge_add,whole.ordinary_price]
    exact fun _ m n => (n m).elim
  | tie h t hf pf sm =>
    refine whole.insert_safe old history safe rfl rfl t (h.tie_patch t hf pf) ?_
    intro x m edge
    obtain ⟨hx,eq⟩ := h.touched m edge
    have lab := h.heads hx
    have no := (B.mem_head.mp lab).2
    rw [history.free_price old.toForest no,Board.base_head lab,eq]
    exact ⟨rfl,history.clear old.toForest no⟩

end Event
end FastLDMI.HI
