import NR53.TrailCard
import NR53.TerminalArchive

/-! Every actual terminated run admits a weak certificate with at most four times the working rank plus three auxiliary pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Terminal
open Matrix Finset Skew Phys Front Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : Mat F r p}
  {J K : Selection p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p (∅ : Selection r)) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {v : Addr} {x : Tableau F} {z : Depot F} {l : Ordinary.Answer}
  {d₀ : Packing.IndexStack F}

structure Compact (A : Mat F r p) (w : Fin p → ℤ) (J : Selection p)
    (z : Depot F) (v : Addr) (a : Fin p × Bool ≃ Fin n) : Prop where
  basis : CompletePairs A J
  names : ∀ (i : Fin p) b, name v i.val b = (a (i,b)).val
  data : Bands.Report (Branched.start z 0) A J w a
  rows : Bands.Level.count (Branched.start z 0) = r
  ready : Bands.Level.Sound n (Branched.start z 0)

theorem compact (q : Full A w L J ∅ l (z,x,v) d₀) (o : Restart.Oriented J v x) (m : anchored z) :
    ∃ (n : ℕ) (a : Fin p × Bool ≃ Fin n), Compact A w J z v a := by
  obtain ⟨n,τ,C,s,h,g,_,u⟩ := q.shared
  have b := source h g.names u o
  have f := h.rates q.ready
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,c⟩ := q.ready
  have e := c.length.symm.trans h.filed.length
  subst N
  have a : Bands.Ordered n (Branched.start z 0) := by
    unfold anchored at m
    rwa [h.filed.length] at m
  have t := Bands.report h.filed.trace c.stack a b f.pair
  have y := Bands.Level.sound c.stack.root.data a
  refine ⟨n,allLegs τ,b.basis,fun i d => ?_,t,Bands.report_rows b h.filed.trace.paint y.bound,y⟩
  cases d
  · exact g.names.tip i
  · exact g.names.other i

end NR53.Branched.Terminal
