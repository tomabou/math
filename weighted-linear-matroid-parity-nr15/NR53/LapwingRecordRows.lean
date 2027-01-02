import NR53.LapwingFlightLanded
import NR53.WideLabLandedRows

/-! The deterministic postorder file preserves the required row inclusions even when no live singleton survives. -/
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

structure Filed (y : Reentry F) (u : ℕ) : Prop where
  rows : Wave.KeepsRows y.width y.source.rows y.source.tape y.ranges.1
  slots : y.ranges.1.1 ≤ 38*u^12

set_option maxHeartbeats 1100000 in
theorem InFlight.filed
    (u : InFlight o K costs L J₀ v k x S answer b₀ head len M D₀ rank maxH width span tick N opt) :
    let z := Restart.keepBoth x.width m d b₀ head answer.2
    Filed (afterUpdate x z len m width span tick) opt.1 := by
  intro z
  obtain ⟨τ,e,D,J,c,root,ρ,π,p,s,Q,G,A,Δ,nm,gate,stored,ref,sound,ask,
    facts,large,lens,tm,supply,cap,lit,carry,flags⟩ := u.data
  have live : ∀ i : Fin d, answer.2 i.val = true ↔ i ∈ chosen d answer.2 :=
    fun _ => chosen_iff.symm
  obtain ⟨g,τ',idx,_⟩ := Restart.reindex_both u.subset nm gate live x.bitAt costs J
  obtain ⟨w,b,t,root',ρ',Z,q,P₁,A₁,C,H,φ,a,P,G',f,T,ins,next,out,ch,el,pack,port,
    D',J',J₁,bk,snd',ref',tight,feas'⟩ :=
    sound.open_wave stored ref u.feas idx ask large lens facts.light rfl supply
  refine ⟨pack.keepsRows ask.ready el,?_⟩
  have bound := (Bound.supported_rank ask.ready ins ch).trans (Nat.mul_le_mul_left _ supply.rank)
  have q := el.records (show 2*x.height ≤ 4*rank by omega)
  have pos := supply.dimension
  have h := u.window.cap
  change x.notes.1 ≤ _
  omega

/-! The numerical row bound survives the terminal deletion, when there is no subsequent library ticket. -/
section
variable {y₁ : Reentry F}

set_option maxHeartbeats 1100000 in
theorem InFlight.height
    (u : InFlight o K costs L J₀ v k x S answer b₀ head len M D₀ rank maxH width span tick N opt) :
    let z := Restart.keepBoth x.width m d b₀ head answer.2
    let z' := afterUpdate x z len m width span tick
    5 * z'.source.rows ≤ opt.1^12 := by
  intro z z'
  obtain ⟨τ,e,D,J,c,root,ρ,π,p,s,Q,G,A,Δ,nm,gate,stored,ref,sound,ask,
    facts,large,lens,tm,supply,cap,lit,carry,flags⟩ := u.data
  have live : ∀ i : Fin d, answer.2 i.val = true ↔ i ∈ chosen d answer.2 :=
    fun _ => chosen_iff.symm
  obtain ⟨g,τ',idx,_⟩ := Restart.reindex_both u.subset nm gate live x.bitAt costs J
  obtain ⟨w,b,t,root',ρ',Z,q,P₁,A₁,C,H,φ,a,P,G',f,T,ins,next,out,ch,el,pack,port,
    D',J',J₁,bk,snd',ref',tight,feas'⟩ :=
    sound.open_wave stored ref u.feas idx ask large lens facts.light rfl supply
  exact (Nat.mul_le_mul_left 5 (Bound.row_restrict ask.ready ins pack)).trans cap

end

end NR53.Wedge.Spin.Deferred.Ledger
