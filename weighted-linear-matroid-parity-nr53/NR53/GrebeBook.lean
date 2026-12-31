import NR53.GrebeBudget
import NR53.FirecrestBook

/-! Derive the exact square width and distributed bound from the page that the shortest search actually constructs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
variable {a : Argument F} {r : Panel.Reply} {P : Page F}
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {b : Bool}
variable {d : Fan (Fin (size a)) (Fin (input a).count) (Fin (input a).h)}
  {f : Fin (input a).p × Bool → Fin (size a)}
  {ι : Fin (input a).p ⊕ Fin (input a).h → Fin (size a)}
variable {i j : Axis a}
variable [Fintype U] {ρ : Fin (size a) → F}
    {pin : Fin (size a)} {w g : ℤ}
    {A : Form F (Fin (size a) → F)} {v : Fin (size a) → F}
    {Q : H → Tagged F (Fin (size a)) (Fin (count a))}

variable {block : H → Set (Fin (count a))} {cost : Fin (count a) → ℤ}

theorem set_job
    (l : Parts a (R.inputRow ρ) S d f ι)
    (t : Typed (sheet a) R S π σ)
    (e : ∃ T, Wedge.confined R S T ∧ (R.inputRow ρ).success (atN (size a) a.2) T)
    (q : Query π σ pin {j | R.ofAxis j ∈ S} w g (atN (size a) a.2))
    (prices : ∀ i, i ∈ S → Recover.Priced (Q i) (block i) cost)
    (dis : S.PairwiseDisjoint block)
    (small : ∀ i, i ∈ S → UnitAtEmpty (Q i))
    (blank : ∀ j, j ∈ S → Q j ∅ 0 0 1 1) :
    ∃ T, Wedge.confined R S T ∧ (R.inputRow ρ).success (atN (size a) a.2) T ∧
      Indispensable (R.inputRow ρ) (atN (size a) a.2) T ∧
      (∀ i, (shortPage a).used (idAt i) = true ↔ i ∈ actual (Set.range (R.port T))) ∧
      (shortPage a).n true = T.card+1 ∧
      Distributes (shortPage a) (targets R T π σ Q) (tips R T) (heavy a).data (count a) T.card ∧
      Pins.Job (shortPage a) (targets R T π σ Q) (tips R T) (heavy a).data (count a) pin.val
        (Groups.setClaim R S ρ pin v A Q (atN (size a) a.2)) := by
  classical
  have t' : Typed (sheet a) (R.inputRow ρ) S π σ :=
    ⟨t.size,t.gate,t.openAt,t.owns,t.price,t.bit,t.skip⟩
  obtain ⟨T,u,y,i,b,j⟩ := upper_job (A:=A) (v:=v) l t e q blank
  have fit := l.toFields.fit (r:=(heavy a).base.answer) t' q
  have ty : Typed (shortPage a) R S π σ := typed t
  have o := ty.two (Q:=Q) l.dim u y b ⟨fit.zero,fit.grid⟩
  obtain ⟨a₁,a₂⟩ := two_budget y i u o blank prices dis small
  exact ⟨T,u,y,i,b,a₁,a₂,j⟩

end NR53.Recovery.Book
