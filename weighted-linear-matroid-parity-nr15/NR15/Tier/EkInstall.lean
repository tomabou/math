import NR15.Tier.EjSupply
import NR15.Tier.EiParts
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book.Double
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Mid Force
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {a : Argument F} {z : Region} {u : ℕ}

open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {U H : Type} [Fintype U] {D : Skew.Family F (Fin (size (arrive a))) U}
  {R : Hubs D H} {S : Set H} {π σ : Fin (size (arrive a)) → ℤ}
  {Q : H → Tagged F (Fin (size (arrive a))) (Fin (count (arrive a)))}
  {ref : ℕ → Option z.H} {ρ v : Fin (size (arrive a)) → F} {pin : Fin (size (arrive a))}
  {w g : ℤ} {A : Form F (Fin (size (arrive a)) → F)}
  {block : H → Set (Fin (count (arrive a)))} {cost : Fin (count (arrive a)) → ℤ}

set_option maxHeartbeats 650000 in
theorem install
    (h : Budgeted (arrive a) z ref)
    (p : Packing.Shared (R.inputRow ρ) S (page (arrive a)))
    (t : Typed (sheet (arrive a)) R S π σ)
    (e : ∃ T, Wedge.confined R S T ∧
      (R.inputRow ρ).success (atN (size (arrive a)) (arrive a).2) T)
    (q : Query π σ pin {j | R.ofAxis j ∈ S} w g (atN (size (arrive a)) (arrive a).2))
    (prices : ∀ i, i ∈ S → Recover.Priced (Q i) (block i) cost)
    (dis : S.PairwiseDisjoint block)
    (small : ∀ i, i ∈ S → UnitAtEmpty (Q i))
    (blank : ∀ j, j ∈ S → Q j ∅ 0 0 1 1)
    (next : Children (arrive a) R S π σ Q z ref) (label : pivot (arrive a) = pin.val) :
    Serves a z (Groups.setClaim R S ρ pin v A Q (atN (size (arrive a)) (arrive a).2)) := by
  classical
  let c := Groups.setClaim R S ρ pin v A Q (atN (size (arrive a)) (arrive a).2)
  let r : Visit F := ⟨a,z,ref,c⟩
  obtain ⟨_,_,_,l,d⟩ := p.transfer
  obtain ⟨T,u,_,_,_,b,y,j⟩ := set_job (A:=A) (v:=v) l d t e q prices dis small blank
  refine ⟨ref,c,built (r:=r) h ?_,fun _ => id⟩
  intro L m f
  rw [← label] at j
  have a₁ : (shortPage (arrive a)).n true - 1 = T.card := by omega
  rw [← a₁] at y
  exact ⟨⟨↥T,_,_,j,y,connected m f next u⟩⟩

end NR53.Recovery.Book.Double

