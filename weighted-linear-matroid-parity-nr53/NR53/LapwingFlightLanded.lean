import NR53.LapwingFlightStart
import NR53.WideLabLandedWide
import NR53.InitLabPeriodAfterRearm

/-! The post-pivot ledger and its actual compact file, including the empty live set case. -/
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

structure Landed (o : Atlas F V n d m) (K : Mat F d m)
    (costs : Fin m → ℤ) (L : Prices d h) (J₀ : Selection m)
    (v : Log F) (k : ℕ) (answer : Answer) (y : Reentry F)
    (rank maxH N : ℕ) (opt : ℕ × ℕ × Bool) : Prop where
  feasible : Feasible K costs L J₀ (chosen d answer.2)
  data : ∃ (τ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) y.width)
      (e : Fin y.width ↪ Fin n) (D : V → Act F n) (J : Selection m)
      (c : Upper (Fin y.width)), ∃ φ q P G C,
    Stored v e o.base D k ∧ 2 * cost costs J₀ = 2 * cost costs J + o.offset D ∧
    o.Sound K costs L J τ e D c φ φ (leafFees y.width y.source.table)
      q (tones y.width y.source.rows) P G C ∧
    InPort y.source τ y.addr φ y.hidden y.ranges c ∧ Lengths c φ y.lengths ∧
    Bound.Face y.source φ c (Spin.physical (forestForm C G)) q P G ∧
    Flip.Encodes y.source.table.1 (Spin.physical (forestForm C G)) (rowBits y.width y.source.rows) ∧
    c.Lasting φ (tones y.width y.source.rows) ∧
    Reduce.Peel.Wide y.width y.source.tape ∧ y.source.count ≤ 100*N ∧
    Timed c y.lengths ∧
    ((chosen d answer.2).Nonempty →
      ∃ (U V₀ : Type) (_ : Fintype U) (_ : Fintype V₀)
        (D₀ : Family F (Fin y.width) U) (R : Hubs D₀ V₀)
        (pieces : V₀ → FamilyOut F (Fin y.width)),
        y.Armed (a₁:=answer) τ (completed φ τ) C P opt rank maxH N R pieces)

/-! Simultaneous transport of the original basis and physical ledger through the selected pivot and address restriction. -/
section
variable (u : InFlight o K costs L J₀ v k x S answer b₀ head len M D₀ rank maxH width span tick N opt)

include u

set_option maxHeartbeats 1700000 in
theorem InFlight.land :
    let z := Restart.keepBoth x.width m d b₀ head answer.2
    let α := x.updateAt z
    let y := afterUpdate x z len m width span tick
    FitsAt x α ∧
    (∃ (e : Fin x.width ↪ Fin n) (D : V → Act F n) (g : Fin α.1.1 ↪ Fin x.width), ∃ σ,
      Stored v e o.base D k ∧ Assign α g σ) ∧
    (span = opt.1^2 → 1 ≤ opt.1 → opt.1^12 ≤ N → y.Size opt.1 N (200*N)) ∧
    ∃ J₁, Tight K costs L J₀ S J₁ (chosen d answer.2) ∧
      Landed o K costs L J₁ (Ledger.order v α x.answer).run (k+1) answer y rank maxH N opt := by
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
  refine ⟨port.2.2,⟨e,D,g,_,stored,idx.address⟩,?_,J₁,tight,feas',τ',g.trans e,
    D',J',a,φ,q ∘ g,P,G',C.pull (incl F g),bk,ref',snd',port.1,port.2.1,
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

end NR53.Wedge.Spin.Deferred.Ledger
