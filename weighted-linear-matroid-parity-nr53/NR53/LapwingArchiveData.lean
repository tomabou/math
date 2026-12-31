import NR53.LapwingVisibleFlight
import NR53.InitLabPeriodIdleBoundary
import NR53.LapwingFlightLanded
import NR53.LapwingRecordRows
import NR53.InitLabPeriodCarriedThrough
import NR53.LapwingRelightSeed
import NR53.LapwingModelData
import NR53.OrioleFreightStack
import NR53.LapwingWatchModel

/-! The physical fold and the true updated basis give the same answers at every visible ID. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched NR53.Branched.UpperFile NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop
variable {V : Type} [Fintype V] {n k : ℕ} {B : Base V n} {D : V → Act F n}
  {v : Log F} {e : Fin x.width ↪ Fin n}
  
open Phys Refill Rescan.Period Recovery.Extract
open scoped Classical symmDiff
variable [DecidableEq V] {m d h : ℕ} {S U : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : U ⊆ S} {z : Restart.Labels} {root' : Fin x.width → Fin x.width}
  {M : Mem (Pile F)} {D₀ : ℕ} {len : Mem ℕ}
  {o : Atlas F V n d m} {K : Mat F d m} {costs : Fin m → ℤ} {L : Prices d h}
  {J J₀ : Selection m}
  {g : Fin (z.width x.bitAt) ↪ Fin x.width}
  {τ' : Reprice.Task (Ordinary.Name m U) (z.width x.bitAt)}
  {φ : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {a : Upper (Fin (z.width x.bitAt))} {Q : FamilyOut F (Fin (z.width x.bitAt))}
  {G : Ext F (Fin (z.width x.bitAt) → F) ≃ₗ[F] Ext F (Fin (z.width x.bitAt) → F)}
  {f : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {T : Fin (z.width x.bitAt) → FamilyOut F (Fin (z.width x.bitAt))}
open NR53.Branched.Rescan.Period.Bound Substitute.Pool Ordinary
variable {answer : Answer} {opt : ℕ × ℕ × Bool} {rank maxH width span tick N : ℕ}
  {head : Mem ℕ} {b₀ : Addr} {lit : Mem Bool}

section
variable (u : ReadFlight o K costs L J₀ v k x S answer b₀ head len M D₀ rank maxH width span tick N opt)

include u

set_option maxHeartbeats 1700000 in
theorem ReadFlight.land :
    let z := Restart.keepBoth x.width m d b₀ head answer.2
    let α := x.updateAt z
    let y := afterUpdate x z len m width span tick
    FitsAt x α ∧
    (∃ (e : Fin x.width ↪ Fin n) (D : V → Act F n) (g : Fin α.1.1 ↪ Fin x.width), ∃ σ,
      Stored v e o.base D k ∧ Assign α g σ) ∧
    (span = opt.1^2 → 1 ≤ opt.1 → opt.1^12 ≤ N → y.Size opt.1 N (200*N)) ∧
    ∃ J₁, Tight K costs L J₀ S J₁ (chosen d answer.2) ∧
      chosen m answer.1 ∩ o.visible = J₁ ∩ o.visible ∧
      o.Lit (chosen m answer.1) (fun i => y.addr.1 i.val < y.source.rows) ∧
      Docked o K costs L J₁ (Ledger.order v α x.answer).run (k+1) answer y rank maxH N opt
        (fun J _ => chosen m answer.1 = J) := by
  intro z α y
  obtain ⟨τ,e,D,J,c,root,ρ,π,p,s,Q,G,A,Δ,ink,reads,nm,gate,stored,ref,sound,ask,
    facts,large,lens,tm,supply,cap,lit,carry,flags⟩ := u.data
  have live : ∀ i : Fin d, answer.2 i.val = true ↔ i ∈ chosen d answer.2 :=
    fun _ => chosen_iff.symm
  obtain ⟨g,τ',idx,_⟩ := Restart.reindex_both u.subset nm gate live x.bitAt costs J
  have loc : Restart.Locates z ((Branched.layout τ).restrict u.subset) (Restart.injectName τ u.subset) :=
    ⟨rfl,rfl,rfl,nm.restrict u.subset,live,fun _ _ => rfl,fun _ => rfl,fun _ => gate _⟩
  obtain ⟨w,b,t,root',ρ',Z,q,P₁,A₁,C,H,φ,a,P,G',f,T,ins,next,out,ch,el,pack,port,
    D',J',J₁,bk,snd',ref',tight,feas',seen,eq⟩ :=
    sound.open_read stored ref u.feas idx ask large lens facts.light rfl supply
  obtain ⟨surface,uniform⟩ := surface_repacked pack el
    (facts.reversed sound.names rfl ask.ready ins idx)
  have l (i : Fin x.width) :
      i ∈ Rescan.Period.singles (removed (Restart.Units τ) (chosen d answer.2)) ↔
      i ∈ (Branched.layout τ).cuts (chosen d answer.2) := by
    rw [singles_mem,removed_iff,Layout.single]
    rfl
  have paint : o.Lit (chosen m answer.1) (fun i => y.addr.1 i.val < y.source.rows) := by
    refine ink.transport (Z:=Z) (W:=Rescan.Period.singles
      (removed (Restart.Units τ) (chosen d answer.2))) reads ?_ ?_ ?_
    · intro i
      rw [show y.addr.1 i.val = _ from port.1.keys.tip i]
      have j := pack.layout.row ((Branched.layout τ').leg (i,false))
      have same : g ((Branched.layout τ').leg (i,false)) =
          (Branched.layout τ).leg (i,false) := idx.pair.pair _
      rw [← same]
      exact j
    · intro i
      exact (ins.reversal.mask ch i).trans
        ⟨And.right,fun d => ⟨ask.ready.contained d,d⟩⟩
    · intro i h
      exact ((Branched.layout τ).singles (chosen d answer.2)).2 i false ((l _).mp h)
  have hit := reads.eq seen
  refine ⟨port.2.2,⟨e,D,g,_,stored,idx.address⟩,?_,J₁,tight,
    (congrArg (fun A => A ∩ o.visible) hit).trans eq.symm,paint,feas',τ',g.trans e,
    D',J',a,φ,q ∘ g,P,G',C.pull (incl F g),hit,
    surface,idx.signal loc,uniform,bk,ref',snd',port.1,port.2.1,
    (pack.face el).1,pack.encoded,pack.lasting,(pack.wide ask.ready supply).1,
    (pack.wide ask.ready supply).2,?_,?_⟩
  · intro scale pos high
    have lt := (Nat.pow_le_pow_right pos (by decide : 1 ≤ 12))
    rw [pow_one] at lt
    exact after_size (a₁:=answer) ask.ready ins pack port el ch supply u.window scale pos
      (by omega) (by omega) (by omega)
  · apply tm.crop pack.print.frame
    intro i
    change pullLengths _ len i.val = _
    rw [pullLengths,tab_in _ _ (show i.val < (x.updateAt z).1.1 from i.isLt)]
    exact congrArg len (pack.layout.label i)
  intro hi
  have a' := after_rearm (a₁:=answer) ask.ready facts sound.names rfl ins idx loc
    pack port el hi cap supply u.window carry flags
  exact a'

end

/-! Recover the time and excess row-space inequalities even when there is no next ordinary call. -/
set_option maxHeartbeats 1100000 in
theorem InFlight.distances
    (u : InFlight o K costs L J₀ v k x S answer b₀ head len M D₀ rank maxH width span tick N opt) :
    let z := Restart.keepBoth x.width m d b₀ head answer.2
    let z' := afterUpdate x z len m width span tick
    Distance z'.width z'.span z'.elapsed z'.source z'.hidden z'.lengths ∧
    Spare z'.width z'.span z'.elapsed maxH z'.source z'.hidden := by
  intro z z'
  obtain ⟨τ,e,D,J,c,root,ρ,π,p,s,Q,G,A,Δ,nm,gate,stored,ref,sound,ask,
    facts,large,lens,tm,supply,cap,lit,carry,flags⟩ := u.data
  have live : ∀ i : Fin d, answer.2 i.val = true ↔ i ∈ chosen d answer.2 :=
    fun _ => chosen_iff.symm
  obtain ⟨g,τ',idx,_⟩ := Restart.reindex_both u.subset nm gate live x.bitAt costs J
  obtain ⟨w,b,t,root',ρ',Z,q,P₁,A₁,C,H,φ,a,P,G',f,T,ins,next,out,ch,el,pack,port,
    D',J',J₁,bk,snd',ref',tight,feas'⟩ :=
    sound.open_wave stored ref u.feas idx ask large lens facts.light rfl supply
  have facts := Bound.project_back pack ask.ready el carry flags
  exact ⟨facts.1,facts.2.spare⟩

/-! The exact ledger transition also reconstructs the physical prices used in the following scan. -/
section
variable (u : InFlight o K costs L J₀ v k x S answer b₀ head len M D₀ rank maxH width span tick N opt)

include u

set_option maxHeartbeats 1700000 in
theorem InFlight.quoted :
    let z := Restart.keepBoth x.width m d b₀ head answer.2
    let _α := x.updateAt z
    let y := afterUpdate x z len m width span tick
    y.Quoted := by
  intro z α y
  obtain ⟨τ,e,D,J,c,root,ρ,π,p,s,Q,G,A,Δ,nm,gate,stored,ref,sound,ask,
    facts,large,lens,tm,supply,cap,lit,carry,flags⟩ := u.data
  have live : ∀ i : Fin d, answer.2 i.val = true ↔ i ∈ chosen d answer.2 :=
    fun _ => chosen_iff.symm
  obtain ⟨g,τ',idx,_⟩ := Restart.reindex_both u.subset nm gate live x.bitAt costs J
  have loc : Restart.Locates z ((Branched.layout τ).restrict u.subset) (Restart.injectName τ u.subset) :=
    ⟨rfl,rfl,rfl,nm.restrict u.subset,live,fun _ _ => rfl,fun _ => rfl,fun _ => gate _⟩
  obtain ⟨w,b,t,root',ρ',Z,q,P₁,A₁,C,H,φ,a,P,G',f,T,ins,next,out,ch,el,pack,port,
    D',J',J₁,bk,snd',ref',tight,feas'⟩ :=
    sound.open_wave stored ref u.feas idx ask large lens facts.light rfl supply
  obtain ⟨a₂,a₃⟩ := surface_repacked pack el
    (facts.reversed sound.names rfl ask.ready ins idx)
  obtain ⟨q₀,f₀,T₀,t₀⟩ := pack.face el
  exact port.1.quoted (a₁:=answer) q₀ t₀ a₂ (idx.signal loc) a₃ (pullLengths α len) width span tick

end

/-! Pass from the exact compact tape to the new clock and price tables. Only the designated singleton labels change. -/
section
open NR53.Branched.Rescan.Period
variable {j : Reentry F}
  {σ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) j.width}
  {μ : Fin j.width → Fin j.width} {X : Upper (Fin j.width)}
  {S₁ : V → Act F n} {e₁ : Fin j.width ↪ Fin n}

theorem return_timed (v : InPort j.source σ j.addr μ j.hidden j.ranges X)
    (h : Timed X j.lengths) : Timed X (currentLengths j.width j.restored) := by
  intro l β e i u
  rw [j.hidden_time i ((v.marks i).mpr (e.below u))]
  exact h _ _ e _ u

theorem return_clock (v : InPort j.source σ j.addr μ j.hidden j.ranges X)
    (h : Timed X j.lengths) (z : j.Quoted)
    (r : Synced e₁ B S₁ X μ (leafFees j.width j.source.table) (tones j.width j.source.rows)) :
    AtClock e₁ B S₁ j.stock.virtual (completed μ σ)
      (leafPrice j.width (j.stock.strip j.restored))
      (signs (Rescan.Period.Stock.columns j.width j.restored)) (currentLengths j.width j.restored) := by
  have eq : Rescan.Period.Stock.columns j.width j.restored = rowBits j.width j.source.rows :=
    Rescan.Period.Stock.columns_rows _ _
  rw [eq]
  apply (r.at_clock v.marks (return_timed v h)).adjust
  intro i w
  exact ⟨v.paired _ (X.hidden_subset ((v.marks i).mp w)),(congrFun z i).symm,rfl⟩

theorem return_prices (v : InPort j.source σ j.addr μ j.hidden j.ranges X)
    (z : j.Quoted)
    (r : Rates (Branched.layout σ) J costs L (blend e₁ X o.costs (leafFees j.width j.source.table))) :
    Rates (Branched.layout σ) J costs L
      (effective e₁ j.stock.virtual o.costs (leafPrice j.width (j.stock.strip j.restored))) := by
  have e : effective e₁ j.stock.virtual o.costs (leafPrice j.width (j.stock.strip j.restored)) =
      blend e₁ X o.costs (leafFees j.width j.source.table) := by
    funext i
    have eq : j.stock.virtual = j.hidden := rfl
    unfold Reentry.Quoted at z
    simp only [effective,eq,blend,v.marks,z]
  rw [e]
  exact r

/-! Restart the model with all visible changes applied and the gates ready. -/
section
open Restart

def OnWatch (o : Atlas F V n d m) (K : Mat F d m)
    (costs : Fin m → ℤ) (L : Prices d h) (J₀ : Selection m)
    (v : Log F) (k : ℕ) (answer : Answer) (j : Reentry F)
    (rank maxH N : ℕ) (opt : ℕ × ℕ × Bool) :=
  ∃ (σ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) j.width)
    (μ : Fin j.width → Fin j.width)
    (U V₀ : Type) (_ : Fintype U) (_ : Fintype V₀)
    (D₁ : Family F (Fin j.width) U) (R : Hubs D₁ V₀),
    Watched o K costs L J₀ v k answer σ j.stock j.restored μ j.file.table R ∧
    Bound.Guided (a₁:=answer) σ j.restored j.stock μ R (dummyRow σ) (mate σ) (Units σ) ∧
    Bound.Live (a₁:=answer) σ j.restored j.stock j.addr μ j.file.table opt rank maxH N
      j.bound j.span j.elapsed (j.pins j.width) j.startData R (dummyRow σ) (mate σ) (Units σ) ∧
    AllGates D₁ (dummyRow σ)

set_option maxHeartbeats 1800000 in
theorem Docked.watch (u : Docked o K costs L J₀ v k answer j rank maxH N opt
      (fun J _ => chosen m answer.1 = J))
    (eq : chosen m answer.1 ∩ o.visible = J₀ ∩ o.visible)
    (ink : o.Lit (chosen m answer.1) (fun i => j.addr.1 i.val < j.source.rows))
    (q : j.Quoted) (hi : (chosen d answer.2).Nonempty) :
    OnWatch o K costs L J₀ v k answer j rank maxH N opt := by
  obtain ⟨σ,e,D,J,c,φ,p,P,G,C,seen,_,_,_,st,ref,snd,port,lens,face,enc,last,wide,cnt,time,h⟩ := u.data
  obtain ⟨U,V₀,f,g,D₁,R,pieces,arm⟩ := h hi
  obtain ⟨E,y,b,ok⟩ := arm.restaged.trace.matrix
  let A := Spin.physical (forestForm C G)
  have v₀ : Flip.Encodes j.source.table.1 E (Rescan.Period.Stock.columns j.width j.restored) := ok
  have f₀ : A = E := by
    ext i j₀
    exact (enc.read i j₀).symm.trans (v₀.read i j₀)
  have rep := snd.table
  change TableRep o K J σ e D A at rep
  rw [f₀] at rep
  have colors : o.Lit (chosen m answer.1)
      (fun i => Rescan.Period.Stock.columns j.width j.restored
        ((Branched.layout σ).leg (i,false)) = true) := by
    apply ink.same
    intro i
    rw [port.keys.tip,← v₀.color,enc.color]
    simp [rowBits]
  exact ⟨σ,completed φ σ,U,V₀,f,g,D₁,R,
    ⟨u.feasible,eq,colors,e,D,J,E,y,seen,st,ref,snd.leg,snd.path,
      return_clock port time q snd.synced,return_prices port q snd.rates,rep,b,v₀⟩,
    arm.guided,arm.live,arm.restaged.gates⟩

end

end

/-! A single table and its ledger after the physical reversal, including the boundary case of zero remaining rows. -/
section
variable {y₁ : Reentry F}

structure Archived (o : Atlas F V n d m) (K : Mat F d m)
    (costs : Fin m → ℤ) (L : Prices d h) (J₀ : Selection m)
    (v : Log F) (k : ℕ) (answer : Answer) (j : Reentry F)
    (rank maxH N : ℕ) (opt : ℕ × ℕ × Bool) : Prop where
  visible : chosen m answer.1 ∩ o.visible = J₀ ∩ o.visible
  paint : o.Lit (chosen m answer.1) (fun i => j.addr.1 i.val < j.source.rows)
  current : Docked o K costs L J₀ v k answer j rank maxH N opt
    (fun J _ => chosen m answer.1 = J)
  quoted : j.Quoted
  filed : Filed j opt.1
  distance : Distance j.width j.span j.elapsed j.source j.hidden j.lengths
  spare : Spare j.width j.span j.elapsed maxH j.source j.hidden

theorem Archived.watch (q : Archived o K costs L J₀ v k answer y₁ rank maxH N opt)
    (hi : (chosen d answer.2).Nonempty) :
    OnWatch o K costs L J₀ v k answer y₁ rank maxH N opt :=
  q.current.watch q.visible q.paint q.quoted hi

end

end NR53.Wedge.Spin.Deferred.Ledger
