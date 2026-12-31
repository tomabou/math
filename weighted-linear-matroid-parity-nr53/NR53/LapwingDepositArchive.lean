import NR53.InitLabPeriodInitialOpen
import NR53.InitLabPeriodBroadSpace
import NR53.WideLabHiddenTicket
import NR53.RescanNext
import NR53.LapwingShelfSetup

/-! The original lower board is admissible using only the initial room and height bounds. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover
open Phys Phys.Reader Phys.Bands.Level Tables Front Ordinary Packing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {a : Settings} {z : State F}
  {d k N : ℕ} {δ : ℝ}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d}
  {τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z)}
  {C : Matrix (Fin (width z)) (Fin (width z)) F} {s : Fin (width z) → ℤ}
  {T : Fin (width z) → Fin (width z) → F} {board : Flip.Board F}
  {U G : Type} [Fintype U] {D : Family F (Fin (width z)) U}
  {R : Hubs D G} {P : G → FamilyOut F (Fin (width z))}
  {g : Fin (width z) → Prop} {μ : Fin (width z) → Fin (width z)}
  {ι : ↥(live a z) → Fin (width z)} {machine : Stock.Engine F k δ}
open Wedge.Spin Spin.Deferred Spin.Deferred.Ledger
open NR53.Branched.UpperFile
open Recovery.Extract Substitute.Pool
open NR53.Branched.Rescan.Period.Bound Restitch
open Projection
variable {K N₀ : ℕ} {slots : Slim.Start F}

theorem Projection.Starting.hidden_ticket
    (b : Starting a z N A w τ C s) (q : Current a A w L z)
    (y : Room a z N) (f : Supports z N) (hi : (live a z).Nonempty)
    (m : Hidden.Matched (cabinet z) (Recording.label τ) s) :
    Hidden.Ticket (width z) (height z) a.2.1.1 N (cabinet z) (entryTables a z)
      z.2.1.2.1.1 := by
  obtain ⟨U,G,t,t₁,D,R,P,g,μ,ι,c⟩ := chart q
  obtain ⟨i,v⟩ := hi
  have : NeZero (width z) := ⟨ne_of_gt (Nat.zero_lt_of_lt (ι ⟨i,v⟩).isLt)⟩
  have r := y.row
  have p : 0 < a.2.1.1 := by
    by_contra! u
    rw [show a.2.1.1 = 0 by omega,zero_pow (by decide)] at r
    omega
  have l := y.span
  have fee := Broad.light q f
  unfold Rescan.Light at fee
  rw [ticket_value (q.full.reader_ready q.sums)] at fee
  exact Hidden.allowEntry (r:=height z) (n:=width z) b.check c.stack.root.data.bound rfl b.signs.symm m
    (fun j => q.sums _ j.isLt) (b.encodes q) (by omega) p (by omega) y.scale fee
    ((Broad.logDepth y f).trans (Nat.mul_le_mul_left 8 (logFactor_mono (by omega)))) _ _

/-! Produce a restorable initial archive with the same table operators, certified shelf ranges and the original screen. -/
set_option maxHeartbeats 1300000 in
theorem Projection.Opening.deposit (x : Opening a z slots A w L δ k K N₀ N)
    (q : Current a A w L z) (y : Room a z N) (f : Supports z N)
    (hi : (live a z).Nonempty) (br : Bound.Broad (width z) (cabinet z)) :
    ∃ o : Ledger.Atlas F (Pivots a z) (width z) a.1.1 a.1.2,
      Ledger.Backing o (cabinet z) z.2.1.2.1.1 z.2.1.2.2 z.2.2 (height z)
        (a.2.1.1^2) (a.2.1.1^4) a.2.1.1 N ∧
      o.costs = leafPrice (width z) (cabinet z) ∧
      (∀ j, (o.base.axis j).val = (Tables.leaves (entryTables a z)).2 j.val) ∧
      Kit.Ready (launchTurn a z slots (projected a z)).kit (a.2.1.1^2) N ∧
      Operating o A w L (selected a z) (firstCount a z) z.1 (Rescan.marked a)
        (Rescan.visible a) (params a) (launchTurn a z slots (projected a z))
        δ k K N₀ N (a.2.1.1^12) (smallLimit a) := by
  obtain ⟨τ,C,s,R₀,ν,P₀,B₀,o,b,r,ax,twin,area,sz,matched,enc,ready,op⟩ := x
  obtain ⟨γ,h,g,t⟩ := r.reconstruct (ticket_identifies τ) sz o.orig o.info
  have colors : ∀ j, (γ j).uniform B₀.side := by
    intro j
    apply (g j).1.charge
    intro i m₀ y _ e
    rw [← r.color]
    rw [(h.cards j).zone] at m₀
    exact twin_real twin (area j m₀) e
  let a₀ : LowerFiles τ B₀ P₀ (cabinet z) C (savedDepth a z) := ⟨γ,o.lower,h,g,colors⟩
  have ticket := b.hidden_ticket q y f hi matched
  refine ⟨a₀.atlas,⟨b.names,ticket,br,r.color.symm.trans b.signs.symm,C,s,R₀,ν,savedDepth a z,r,g,t,matched,enc⟩,
    rfl,ax,ready,?_⟩
  refine ⟨op.settings,op.params,op.marked,op.screen,?_,op.reserve,op.cap,op.primed,?_⟩
  · obtain ⟨p₀,c₀,d₀,r₀,n₀,k₀,h₀,u₀,y₀,v₀,t₀,l₀,e₀,s₀,a₁,g₀⟩ := op.bounds
    exact ⟨p₀,c₀,d₀,r₀,n₀,k₀,h₀,u₀,y₀,v₀,t₀,l₀,e₀,s₀,a₁,g₀⟩
  obtain ⟨n,p,σ,root,ρ,prior,G,Q,E,X,Y,fu,fg,D,R,mo,act,info,gates⟩ := op.record
  exact ⟨n,p,σ,root,ρ,prior,G,Q,E,X,Y,fu,fg,D,R,⟨mo.feasible,mo.visible,mo.paint,mo.active⟩,
    act,info,gates⟩

end NR53.Branched.Rescan.Period
