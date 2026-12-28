import GMP.Panels.RealDecompose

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

namespace Scene

variable {h} (P : h.Scene) {e f : h.Badge}

noncomputable def score (r w : Row n m) :=
  if P.on r then
    match h.unpack r with
    | some (.inr d) => h.mass (h.encoding d.group d.key true) (h.keyAt w)
    | _ => 0
  else 0

theorem score_eq (live : P.on r) (read : h.unpack r = some (.inr d)) (w : Row n m) :
    P.score r w = h.mass (h.encoding d.group d.key true) (h.keyAt w) := by
  rw [score,ite_eq_left live,read]

theorem score_late (live : P.on r) (high : 3 ≤ (h.word r).kind)
    (later : h.keyOrder (h.keyAt r) (h.keyAt w)) :
    P.score r w = 0 := by
  obtain ⟨J,j,⟨q,k,eq,t⟩⟩ := h.shell_at high
  have read := (congrArg h.unpack eq).symm.trans (h.loc_read t k)
  rw [P.score_eq live read w]
  rw [h.key_read read] at later
  by_contra hit
  rcases wq : h.keyAt w with _|y <;> rw [wq] at hit later
  · cases q <;> exact later
  have me := h.named_mass (C := h.encoding (.inl J) q true) (x := y) hit
  rcases q with _|x
  · exact me.1 rfl
  have sc : h.scanned J j x := k
  have sy := h.support_readable J ((h.level_of_scan sc).trans sc.2.2) hit
  exact (h.projection me.1).2.2 (h.triangle (h.peak J) sc.1 sc.2.1 sy.2.1 me.2 later)

theorem score_diag (live : P.on r) (high : 3 ≤ (h.word r).kind)
    (fail : P.score r r ≠ 1) : ∃ x, h.keyAt r = some x ∧ t.Sealed x := by
  obtain ⟨J,j,⟨q,k,eq,t⟩⟩ := h.shell_at high
  have read := (congrArg h.unpack eq).symm.trans (h.loc_read t k)
  rw [P.score_eq live read r,h.key_read read] at fail
  rcases q with _|x
  · have zero : ∀ x : Node n m, h.clear 0 x = 0 := by intro x; simp [clear]
    change h.mass 0 none ≠ 1 at fail
    exact (fail (by simp [mass,zero])).elim
  refine ⟨x,h.key_read read,?_⟩
  by_contra openAt
  apply fail
  have sc : h.scanned J j x := k
  change h.mass (h.projected J.val (h.active J.val x)) (some x) = _
  rw [mass,clear,ite_eq_right openAt]
  exact Pf.nonzero _ (h.visible_iff.mp (h.source_weight sc)).1

end Scene

end GMP.Panels.FrozenChart
