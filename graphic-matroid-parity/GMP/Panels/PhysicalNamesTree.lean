import GMP.Panels.PhysicalCuts

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}


open GMP.Search.Cuts.Family

theorem cursor_iff (hi : h.family.keep k i) (p : GMP.Search.Cuts.Token (Node n m))
    (on : h.family.active p) :
    h.fits.tree.Below (h.CutId i) (h.family.cursor k p).1 ↔ i ∈ h.family.chain k p := by
  suffices stage : ∀ r (p : GMP.Search.Cuts.Token (Node n m)), h.family.active p →
      h.fits.tree.rank (h.family.cursor k p).1 < r →
      (h.fits.tree.Below (h.CutId i) (h.family.cursor k p).1 ↔
        i ∈ h.family.chain k p) from stage _ p on (Nat.lt_succ_self _)
  intro r
  induction r with
  | zero => intro _ _ e; omega
  | succ r ih =>
    intro q act small
    by_cases hit : (h.family.chain k q).Nonempty
    · let j := (h.family.chain k q).min' hit
      have one : j ∈ h.family.chain k q := min'_mem _ hit
      have hj := (mem_chain.mp one).1
      have eq : (h.family.cursor k q).1 = h.CutId j := congrArg Prod.fst (cursor_nonempty hit)
      rw [eq] at small ⊢
      have e := h.cut_edge hj
      have tail := ih (.wall j) hj.1 (Nat.lt_of_lt_of_le e.lt (Nat.le_of_lt_succ small))
      constructor
      · intro below
        rcases below.last with same|⟨past,_⟩
        · exact h.frame.date.cid_inj hi hj same ▸ one
        rw [e.tab] at past
        exact h.frame.date.transit act one (tail.mp past)
      · intro two
        by_cases same : i = j
        · rw [same]; exact .here
        have sub := h.frame.date.by_index act one two (min'_le _ _ two)
        exact .step (tail.mpr (mem_chain.mpr ⟨hi,sub,fun a => same (GMP.Search.Cuts.Token.wall.inj a).symm⟩)) e
    · have empty := not_nonempty_iff_eq_empty.mp hit
      rw [cursor_blank empty,empty]
      exact iff_of_false (fun b => b.last.elim (cid_pos _ _ _).ne'
        (fun e => (Nat.lt_irrefl 0) e.2.1)) (notMem_empty _)

end GMP.Panels.FrozenChart

