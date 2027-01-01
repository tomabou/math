import FastLDMI.Gate.View.Program

/-! # Validity of each entered child call

Only a non-skipped child with a nonempty collected index list can reach
the desk. The ordering and its inverse below are the outputs of the
same vector construction and scatter as in the execution.
-/
open Matrix Finset LDMI Sum
namespace FastLDMI.Gate.View
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo Platter
open Platter.Concrete (erase)
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 4000
set_option maxHeartbeats 380000
set_option linter.unusedSectionVars false
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {P : Input V K} {L : Matrix V V K} {X : Store V K}
    {h : V} {Y : Badge.Info V K} {z : V → Spoke.Cell V K}
    {M γ b c t f g w : ℕ} {ε : ℝ}
    {e : Fin b → V} {idx : V → Fin b} {l : List V}
    {d : Plan ε V K}
variable (s : Scene d M γ f t c g w P X L Y z)
include s

theorem issued (p : P.mate h ≠ h) (u : Piece d X g h e idx) :
    (issue (erase d) P.mate X e idx h).Live := by
  have a := s.localSolver u.small.1 b u.small.below u.fits
  obtain ⟨v,⟨j,r,_⟩,_⟩ :=
    a.run s.alt s.honest (s.stored u.fixed) u.layout u.head (s.paired p)
  refine ⟨v,31+j,?_⟩
  rw [issue_clock]
  exact ⟨j,r,rfl⟩

variable (π : V ≃ Fin d.axis.len) (y : Platter.State V K)
    (p : P.mate h ≠ h) (u : h ∈ sons univ X.m) (k : h ∉ d.high g X.m)

include p in
theorem serviced (r : Piece d X g h e idx) :
    (service (erase d) π P.mate X z h e idx y).Live := by
  unfold service
  rw [Flow.live_bind]
  refine ⟨issued s p r,?_⟩
  simp only [Flow.live_atom]
  exact Flow.atom_live _

include p u k in
theorem started (j : Fin l.length) (m : l.Nodup) (q : l.toFinset = part univ X.m h) :
    (start (erase d) π P.mate X z h l j y).Live := by
  have e := Slate.span m q
  rw [members] at e
  have a := (Slate.index_ok d.axis (slots l.length) e.inj j).1
  have h' : l.get ((Slate.index d.axis (slots l.length) l.get j).val h) = h := by
    obtain ⟨i,v⟩ := e.fill h ⟨trivial,(mem_sons.mp u).2⟩
    rw [← v,a i]
  have small : narrow d.ties d.N g l.length := by
    rw [← List.toFinset_card_of_nodup m,q]
    exact not_not.mp (fun z => k (mem_filter.mpr ⟨u,z⟩))
  simp only [start,Flow.live_atom,vector_val]
  apply serviced s π y p
  exact ⟨e,a,h',small⟩

include p u k in
theorem attempted (m : l.Nodup) (q : l.toFinset = part univ X.m h) :
    (attempt (erase d) π P.mate X z h l y).Live := by
  cases l with
  | nil => exact Flow.inspect_nil (Flow.atom_live _)
  | cons i l =>
    apply Flow.inspect_cons
    exact started s π y p u k _ m q

end
end FastLDMI.Gate.View
