import NR53.DunlinWavePosted
import NR53.PetrelStepFeed
import NR53.WideLabSurveyStock

/-! The search request, the physical ledger update, and reopening the compact table agree on the chosen word and the remaining singleton addresses. -/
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

theorem realm_partners (τ : Reprice.Task (Ordinary.Name m S) x.width) :
    Refill.Partners (Restart.realm τ) := by
  intro i h
  obtain ⟨j,t⟩ := Restart.external h
  rcases t with rfl|rfl
  · exact ⟨_,Restart.gate_out τ j,(Restart.gate_pair τ j).symm⟩
  · exact ⟨_,Restart.unit_out τ j,Restart.gate_pair τ j⟩

set_option maxHeartbeats 2100000 in
theorem Atlas.Sound.open_wave
    (u : o.Sound K costs L J τ e D c root ρ π p (signs s) P₀ A₀ A)
    (entry : Stored v e o.base D k)
    (ref : 2 * cost costs J₀ = 2 * cost costs J + o.offset D)
    (feas : Feasible K costs L J₀ S)
    (idx : Restart.Reindexed τ sub z x.bitAt g τ')
    (ask : Requesting x r c root ρ π p s P₀ A₀ A Δ (removed (Restart.Units τ) U))
    (large : LargeBlocks c root) (times : Lengths c root len)
    (lit : ∀ i, s (Restart.Units τ i) = true) (sz : z.size = x.width)
    {rows N : ℕ} (supply : Wave.Stock x s M D₀ rows N) :
    ∃ w b t root' ρ' Z q P₁ A₁ C H φ a Q G f T,
      let W := Rescan.Period.singles (removed (Restart.Units τ) U)
      Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p
        (signs s) A₀ A w b t Z W q P₁ A₁ C H ∧
      Next x c root' ρ' (twist (Z++W) π) q (switched s (Z++W)) P₁ A₁ C H ∧
      (∀ i ∉ c.hidden, root' i = root i) ∧ Chose Δ c.zone A₀ t ∧ Eligible x M D₀ Z ∧
      Repacked x (x.updateAt z) c root' (twist (Z++W) π) q
        (switched s (Z++W)) A₁ C g φ a Q G f T ∧ Reissued x z len τ' φ a ∧
      ∃ D' J' J₁, Stored (Ledger.order v (x.updateAt z) x.answer).run (g.trans e) o.base D' (k+1) ∧
      o.Sound K costs L J' τ' (g.trans e) D' a φ φ (leafFees _ (x.packAt (x.updateAt z)).table)
        (q ∘ g) (tones _ (x.packAt (x.updateAt z)).rows) Q G (C.pull (incl F g)) ∧
      2 * cost costs J₁ = 2 * cost costs J' + o.offset D' ∧
      Tight K costs L J₀ S J₁ U ∧ Feasible K costs L J₁ U := by
  obtain ⟨w,b,t,y,h₀,fee,nz,ch⟩ := ask.chosen
  have r := ask.ready
  obtain ⟨root',ρ',Z,q,P₁,A₁,C,H,ins,next,_,out⟩ := r.act h₀ fee nz ch
  have eq (i : Fin x.width) : i ∈ Z ↔ i ∈ Δ :=
    (ins.reversal.mask ch i).trans ⟨And.right,fun d => ⟨r.contained d,d⟩⟩
  have partners : Refill.Partners c.zone := by rw [u.names.zone]; exact realm_partners τ
  have el := r.eligible partners h₀ fee nz ch supply.compact supply.padded
    supply.uses supply.bounded (List.nodup_append.mp ins.reversal.nodup).1 eq
  obtain ⟨φ,a,Q,G,f,T,pack,port⟩ := r.reopen u.names large times lit rfl ins next
    out ch idx sz el
  exact ⟨w,b,t,root',ρ',Z,q,P₁,A₁,C,H,φ,a,Q,G,f,T,ins,next,out,ch,el,pack,port,
    u.posted entry ref feas idx rfl r.outside nz fee ins next out pack⟩

end NR53.Wedge.Spin.Deferred.Ledger
