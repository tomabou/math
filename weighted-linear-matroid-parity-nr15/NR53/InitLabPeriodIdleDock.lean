import NR53.InitLabPeriodIdleBoundary
import NR53.LapwingFlightLanded

/-! Produce the terminal file using the same orientation, addresses and updated clock as an ordinary reversal. -/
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

variable {R₀ : Selection m → (V → Fin n) → Prop}
variable (u : Boundary o K costs L J₀ v k x S answer b₀ head len M D₀ rank maxH width span tick N opt R₀)
include u

set_option maxHeartbeats 1700000 in
theorem Boundary.land :
    let z := Restart.keepBoth x.width m d b₀ head answer.2
    let α := x.updateAt z
    let y := afterUpdate x z len m width span tick
    FitsAt x α ∧
    (∃ (e : Fin x.width ↪ Fin n) (D : V → Act F n) (g : Fin α.1.1 ↪ Fin x.width), ∃ σ,
      Stored v e o.base D k ∧ Assign α g σ) ∧
    (span = opt.1^2 → 1 ≤ opt.1 → opt.1^12 ≤ N → y.Size opt.1 N (200*N)) ∧
    Docked o K costs L J₀ (Ledger.order v α x.answer).run (k+1) answer y rank maxH N opt R₀ := by
  intro z α y
  obtain ⟨τ,e,D,J,c,root,ρ,π,p,s,Q,G,A,pred,nm,gate,stored,ref,sound,ask,
    facts,large,lens,tm,supply,cap,lit,carry,flags⟩ := u.data
  have live : ∀ i : Fin d, answer.2 i.val = true ↔ i ∈ chosen d answer.2 :=
    fun _ => chosen_iff.symm
  obtain ⟨g,τ',idx,_⟩ := Restart.reindex_both u.same.le nm gate live x.bitAt costs J
  have loc : Restart.Locates z ((Branched.layout τ).restrict u.same.le) (Restart.injectName τ u.same.le) :=
    ⟨rfl,rfl,rfl,nm.restrict u.same.le,live,fun _ _ => rfl,fun _ => rfl,fun _ => gate _⟩
  obtain ⟨w,b,t,root',ρ',Z,q,P₁,A₁,C,H,φ,a,P,G',f,T,_,_,ins,next,out,ch,el,pack,port,
    D',pins,bk,snd',ref'⟩ :=
    sound.open_idle stored ref u.same idx ask large lens facts.light rfl supply
  obtain ⟨surface,uniform⟩ := surface_repacked pack el
    (facts.reversed sound.names rfl ask.ready ins idx)
  refine ⟨port.2.2,⟨e,D,g,_,stored,idx.address⟩,?_,by rw [u.same]; exact u.feas,τ',g.trans e,
    D',J,a,φ,q ∘ g,P,G',C.pull (incl F g),by simpa only [pins] using pred,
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

end NR53.Wedge.Spin.Deferred.Ledger
