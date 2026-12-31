import NR53.LapwingArchiveData
import NR53.InitLabPeriodIdleDock

/-! On an exchange the new real basis is tight. At a boundary without an exchange we preserve the previous real basis. -/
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
variable {y₁ : Reentry F}

set_option maxHeartbeats 1500000 in
theorem ReadFlight.close
    (u : ReadFlight o K costs L J₀ v k x S answer b₀ head len M D₀ rank maxH width span tick N opt)
    (stay : ¬(chosen d answer.2).card < S.card →
      chosen m answer.1 ∩ o.visible = J₀ ∩ o.visible ∧
      Boundary o K costs L J₀ v k x S answer b₀ head len M D₀ rank maxH width span tick N opt
        (fun J _ => chosen m answer.1 = J)) :
    let z := Restart.keepBoth x.width m d b₀ head answer.2
    let α := x.updateAt z
    let j := afterUpdate x z len m width span tick
    ∃ J₁, Tight K costs L J₀ S J₁ (chosen d answer.2) ∧
      (¬(chosen d answer.2).card < S.card → J₁ = J₀) ∧
      Archived o K costs L J₁ (Ledger.order v α x.answer).run (k+1) answer j rank maxH N opt := by
  intro z α j
  have a := u.flight
  have j₀ := a.distances
  obtain ⟨_,_,_,J₁,t,e,paint,docked⟩ := u.land
  by_cases s : (chosen d answer.2).card < S.card
  · exact ⟨_,t,fun w => (w s).elim,e,paint,docked,a.quoted,a.filed,j₀.1,j₀.2⟩
  obtain ⟨e,h⟩ := stay s
  exact ⟨J₀,by rw [h.same]; exact Tight.refl u.feas.basis,fun _ => rfl,e,paint,h.land.2.2.2,
    a.quoted,a.filed,j₀.1,j₀.2⟩

end NR53.Wedge.Spin.Deferred.Ledger
