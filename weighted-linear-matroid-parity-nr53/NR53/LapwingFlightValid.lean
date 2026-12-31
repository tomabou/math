import NR53.LapwingFlightLanded
import NR53.InitLabPeriodReverseValid

/-! Every nonempty residue activates the proved compact restart program. -/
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

theorem Landed.unpacked {y₀ : Reentry F}
    (u : Landed o K costs L J₀ v k answer y₀ rank maxH N opt)
    (hi : 0 < (chosen d answer.2).card) : y₀.Unpacked := by
  obtain ⟨τ,e,D,J,c,φ,q,P,G,C,_,_,_,_,_,_,_,_,_,_,_,arm⟩ := u.data
  obtain ⟨U,V,_,_,D₀,R,pieces,j⟩ := arm (Finset.card_pos.mp hi)
  exact j.unpacked

/-! The report, reversal and journal share one computed set of addresses and a single retained mask. -/
section
open NR53.Branched.Rescan.Period.Bound.Reversal
variable {j : Reversal F}
  {o₀ : Atlas F V n j.rows j.pairs} {A₂ : Mat F j.rows j.pairs}
  {w₀ : Fin j.pairs → ℤ} {L₀ : Prices j.rows h} {I₀ : Selection j.pairs}
  {S₀ : Selection j.rows}

set_option maxHeartbeats 900000 in
theorem reversal_valid
    (u : InFlight o₀ A₂ w₀ L₀ I₀ j.log k j.cargo.launch S₀ j.answer
      j.kit.addr j.kit.depot.1.1.1.2.1 j.lengths j.cargo.cells j.cargo.depth
      rank maxH j.limit (j.scale^2) j.kit.tick N opt)
    (g : j.cargo.Sound rank maxH j.limit N)
    (scale : opt.1 = j.scale) (cap : j.scale^12 ≤ N)
    (depth : 4*(maxH+2)+5+j.limit ≤ 10000*j.scale^4)
    (rows : j.rows ≤ N) (ambient : n ≤ N) (count : k ≤ 64*j.scale^12) :
    j.Valid rank maxH N ∧
    ∃ J₁, Tight A₂ w₀ L₀ I₀ S₀ J₁ (chosen j.rows j.answer.2) ∧
      Landed o₀ A₂ w₀ L₀ J₁ j.book.run (k+1) j.answer j.next rank maxH N opt := by
  have rk := u.window.cap
  rw [scale] at rk
  have pos : 1 ≤ j.scale := by
    by_contra! e
    have h : 0 < j.scale^12 := g.smooth.dimension.trans_le rk
    rw [show j.scale = 0 by omega] at h
    norm_num at h
  have w : 1 ≤ N := g.smooth.dimension.trans_le g.smooth.maximum
  obtain ⟨fits,⟨e,D,g₀,σ,rec₀,idx⟩,size,t,hi,l⟩ := u.land
  refine ⟨⟨g,rk,cap,depth,fits,u.window.tags,rows,record (a:=j) rec₀ idx pos w ambient count,
    ?_⟩,t,hi,l⟩
  intro good
  rw [scale] at size
  exact ⟨l.unpacked good,size rfl pos cap⟩

end

end NR53.Wedge.Spin.Deferred.Ledger
