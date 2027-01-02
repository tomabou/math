import NR15.Press.Plan

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Press

open NR53 NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Front NR53.Phys
open NR53.Ordinary NR53.Phys.Reader NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed NR53.Phase NR53.Wedge NR53.Branched.Rescan.Period
open scoped Classical symmDiff
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {n m r p h k b i j d l c D : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {v : Addr} {e u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d₀ : Packing.IndexStack F} {y : Branched.Sheet F}

set_option maxHeartbeats 2000000 in
theorem invoice (a₀ : Branched.Full A w L J S e (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks u K T) (f : Tight A w L J S K T)
    (s : Rounds.Summed z) (g : Setup δ (sheet r p z v e u x) m k n b D) :
    Grant δ (sheet r p z v e u x) m n k (4*b+5+D) (bill δ m k n) := by
  let y := sheet r p z v e u x
  have t : Supported y := supported a₀ b₀ c f s
  have a : 14*z.1.1.1.1.2+5 ≤ m*m := g.allowance
  have q : z.1.1.1.1.1 + m*m + p + r + 4 ≤ n := g.size
  have h : span y = z.1.1.1.1.1 := t.ready.1.1.1
  have j : m + moves (sheet r p z v e u x) ≤ k := g.actual
  have d : Flip.height (Flip.build (instruction (rev y))) ≤ 2*z.1.1.1.1.2 :=
    t.ready.1.1.2.2
  refine ⟨t,(limit_open a₀ b₀ s).trans (g.room.opening (by omega) (by omega) g.records g.piles),
    cover g.room (by omega) t.ready.1 (by omega),g.room.pos,?_,d.trans (by omega),j,
    g.room.panel (h.le.trans (by omega)),?_,crop g.room (by omega),
    writing a₀ c f g.room (by omega) (by omega) g.records t.ready.1⟩
  · exact lt_of_lt_of_eq g.span h.symm
  obtain ⟨l,Z,w,e,t,r⟩ := counts a₀ b₀ c f
  refine ⟨Z,w,plan g Z w e r rfl (direct_size z x),g.room.canvas ?_⟩
  omega


end NR15.Press
