import FastLDMI.Audit.FiniteCargo.Maintained

/-! The same limit is preserved through every doubling step of the batch loop. -/

namespace FastLDMI.FiniteCargo
open LDMI LDMI.Check Global Global.Cache Numeric Numeric.Dynamic
noncomputable section

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] {m n : ℕ}
  {r : Rig (Fin m) I K n} {c : Marked.Controller (Fin m) I K}
  {p : Finder.Plate.Process (Fin m) I K} {d : Data (Fin m) I}
  {x y : Packet (Fin m) I K} {a : I → ℤ} {q : Cap} {t : ℕ}

variable (h : CellAudit.Linked r p c)
include h

theorem Fixed.loop {L : ℕ} (u : 2 < L) (w : r.axes.len < L)
    (s : Fixed r L x.2.2) (v : Marked.Loop c a d x q y t) :
    Fixed r L y.2.2 := by
  induction v with
  | stop go => exact Fixed.attempt h u w s go
  | more go _ _ ih => exact ih (Fixed.attempt h u w s go)

theorem Fixed.batch {L : ℕ} (u : 2 < L) (w : r.axes.len < L)
    (s : Fixed r L x.2.2) (v : Marked.batchOp c a d x y t) :
    Fixed r L y.2.2 := by
  obtain ⟨_,g,_⟩ := v
  exact Fixed.loop h u w s g

theorem loop (s : Bounded r x.2.2) (v : Marked.Loop c a d x q y t) :
    Bounded r y.2.2 := by
  obtain ⟨_,j,k,f⟩ := s.enlarge
  exact (Fixed.loop h j k f v).bounded

theorem batch (s : Bounded r x.2.2) (v : Marked.batchOp c a d x y t) :
    Bounded r y.2.2 := by
  obtain ⟨_,j,k,f⟩ := s.enlarge
  exact (Fixed.batch h j k f v).bounded

end
end FastLDMI.FiniteCargo
