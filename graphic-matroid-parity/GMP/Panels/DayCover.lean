import GMP.Panels.DayMeeting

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

open Commit

namespace Day

variable {P} {bits : Array Bool} {Z : Positions (Row n m)} (Y : P.Day Z)
include Y

open UMP.Shell.Chain

theorem covered (i : Residue.Day k) : ∃ j, Y.sheet.frame j = h.played Z i := by
  rcases i with ⟨c,i⟩|⟨c,i⟩
  · change ∃ j, Y.sheet.frame j = h.highAt Z (c,i)
    by_cases last : i.val = k
    · obtain rfl : i = Fin.last k := Fin.ext last
      fin_cases c
      · exact ⟨inl (inr ()),Y.meeting_left.symm⟩
      exact ⟨inr (inl (inr ())),Y.meeting_right.symm⟩
    let f : Cell k := inl (c,⟨i.val,by omega⟩)
    rcases h.upper_choice (Y.pick_read f) with eq|eq
    · exact ⟨inl f,eq.symm⟩
    exact ⟨inr (inl f),eq.symm⟩
  change ∃ j, Y.sheet.frame j = h.lowAt Z (c,i)
  rcases i with ⟨_|i,hi⟩
  · refine ⟨inr (inr c),?_⟩
    change h.supply (Y.source c).val = h.lowerPort (h.realToken (rowOf Z c 0))
    rw [lowerPort,lowerFace,h.real_row,Y.source_read]
  let f : Cell k := inl (c,⟨i,by omega⟩)
  rcases h.lower_choice (Y.pick_read f) with eq|eq
  · exact ⟨inl f,eq.symm⟩
  exact ⟨inr (inl f),eq.symm⟩

omit Y in
theorem card (k : ℕ) : Fintype.card (Cell k) = 2*k+1 := by
  simp [Cell]

theorem relabel :
    Y.sheet.Regular P.A ∧ Residue.after P.A Y.sheet.frame = Residue.after P.A (h.played Z) := by
  apply Residue.relabel Y.regular _ Y.covered
  simp [V,Residue.Day,Residue.Half]
  omega

theorem unique {i j : Cell k}
    (same : (Y.sheet.slot i).group = (Y.sheet.slot j).group)
    (step : (Y.sheet.slot i).step = (Y.sheet.slot j).step) : i = j :=
  Y.relabel.1.occupied same step

end Day
end Scene

end GMP.Panels.FrozenChart
