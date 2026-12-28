import GMP.Panels.DecodeEscape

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

open Harmonic Matrix

variable {b₀ c₀ : Bit}


include h in
theorem opposite_basis (adj : Adj t.A x y) :
    (config G.matrix s).base x ≠ (config G.matrix s).base y := (history_core _ h.ok).bi.flip adj

theorem marker_side (run : Change.Lineage G.matrix s t h.code)
    (hi : h.family.keep k i) (mx : x ∈ h.members i) (major : h.major x)
    (nz : h.edgeBit i x ≠ 0) :
    (config G.matrix s).base x = (config G.matrix s).base (h.bud i) := by
  let R := (config G.matrix s).base
  let C := h.wave run major
  let E := fun y => if R y = R x then 0 else C y
  have w := h.waveform run major
  have aux (y) (ne : E y ≠ 0) : OnDummy t y := by
    unfold E at ne
    split at ne
    · contradiction
    next diff => exact (w.pure y ne).resolve_left (fun e => diff (congrArg R e))
  have live : h.Carrier E := fun _ ne => .inr (aux _ ne)
  have zero : h.majorPart E = 0 := by
    funext z
    rw [majorPart]
    split
    · next valid =>
      by_contra ne
      exact h.major_dummy (aux _ ne) valid
    rfl
  have kill : h.Killed E := by
    intro e me
    have term (y : Node n m) : Pf.contact t e.1 y * E y =
        if R e.1 = R x then Pf.contact t e.1 y * C y else 0 := by
      by_cases m : Adj t.A e.1 y
      · have ne : R e.1 ≠ R y := h.opposite_basis m
        have eq : R y = R x ↔ R e.1 ≠ R x := by
          exact (show ∀ a b c : Bool, a ≠ b → (b = c ↔ a ≠ c) by decide) _ _ _ ne
        simp only [E,eq,mul_ite,mul_zero,ite_not]
      simp [show Pf.contact t e.1 y = 0 from Physical.zero m]
    simp only [face,term]
    by_cases u : R e.1 = R x
    · simp only [u,↓reduceIte]
      exact h.reply_nil w me
    simp [u]
  by_contra off
  have no := h.quiet_bud live kill zero (h.split hi.1).1
  change E (h.bud i) = 0 at no
  apply nz
  rw [← h.edge_reply run hi mx major w]
  rw [show E (h.bud i) = C (h.bud i) from ite_eq_right (Ne.symm off)] at no
  exact no

end GMP.Panels.FrozenChart
