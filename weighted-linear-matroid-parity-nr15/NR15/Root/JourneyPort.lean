import NR15.Root.Journey
import NR15.Root.Port

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open NR53.Branched Tags
variable {F J : Type} [Field F] [Fintype J] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ}
  {n r l : ℕ} {S T : Selection r} {Z U : Finset (Fin n)}
  {M : Matrix (Plain (Fin n) Y) (Plain (Fin n) Y) F}
  {m : Fin n → Fin n} {g : ↥S → Fin n}

theorem Journey.machine (w : Journey M rank o (axes m g ∅) U a l) :
    ∃ T, Machine M m g rank o T a l ∧ axes m g T = U := by
  induction w with
  | start => exact ⟨_,.start,Units.empty ..⟩
  | @step U Z a b l _ y t v ih =>
    obtain ⟨T,p,rfl⟩ := ih
    obtain ⟨T',s,d⟩ := Units.choose (m:=m) (g:=g) (T:=T) y
    have z := p.step y t ⟨v.rise,v.found,fun _ _ => v.top _⟩ s d
    exact ⟨_,z,by rw [← d,Units.join m g s]⟩


theorem Journey.port {id : Plain (Fin n) Y → ℕ} {G : ℕ} {y : Port.Answer}
    (w : Journey M rank o (axes m g ∅) U a l) (p : l ≤ G)
    (q : l < G → ∀ Z ⊆ axes m g ∅ \ U, Z.card = 2 → ∀ b, Slots.Weak rank a b →
      ¬Nonsingular (remaining M o a U) (next o a b Z))
    (v : Port.Returns id o a (axes m g ∅) (axes m g ∅ \ U) l y) :
    Port.Correct M m g o rank id G y := by
  obtain ⟨T,m₀,rfl⟩ := w.machine
  unfold Port.Correct
  rw [v.count]
  exact ⟨_,_,m₀,p,q,v⟩

end NR15.Root.Board
