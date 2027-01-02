import NR15.Root.StrollHit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks
variable [DecidableEq F] {ι : Axis I Y → ℕ} {s : Stack} {v : Cargo.Desk F}
    {l : List (Axis I Y)} {R V H P : Finset ℕ}
    {m n k₀ p₀ q₀ p₁ q₁ N : ℕ}
    {u u₁ u₂ u₃ : Place (Axis I Y) F}
    {permit : ℕ → Finset (Axis I Y) → Prop}
    {d₀ : Diary F} {c' : Cargo.Canvas F} {D' : Port.Factors F} {mask : Mem Bool}

variable {P₀ : Finset ℕ} {τ : ℕ}
    (f : March K h (priority I rank) ι χ (namesOf Y W) D N permit v u u₁ p₀ q₀)
    (w : Scope K rank o a h W u.S)
    (d : Display.Printed K D ι χ v.1.2 (Cargo.mass u₁.c) (Cargo.notes u₁.c) D')
    (r : Gate.Settled (Cargo.panel u₁.c) D' mask)
include f w d r

theorem Scope.success (p : Gate.tests u.d.1 ≤ τ) (q : τ < Gate.tests u₁.d.1)
    (veto : ∀ j < τ, Gate.denied (Cargo.panel u₁.c) D' u₁.d.1 j)
    (win : Best (Gate.rows (keepAt u₁ mask)) (Gate.task (keepAt u₁ mask) D' u₁.d.1 τ) P₀) :
    Successful K rank o a h W ι χ D N permit v u u₁ p₀ q₀ D' mask τ P₀ := by
  obtain ⟨a₀,a₁,p₁,q₁,p₂,q₂,p₃,q₃,Q,x,s,l,pr,ev,rg,h₀,h₁,su,hp,hq⟩ := f.choose p q
  have at₁ : WindowAt K D ι χ v.1.2 a₁.c u₁.c a₁.d u₁.d D' :=
    ⟨⟨_,_,su.motion.stride⟩,d⟩
  have at₀ := at₁.of_stride ev.stride
  have start := Scope.march pr w at₀ r (fun _ h => veto _ (h.trans_le h₀))
  obtain ⟨j,y,e,entry⟩ := rg.find h₀ h₁
  subst τ

  have sc := entry.scene su.start.rack (rg.tips y) at₁
  have state := Display.trimmed sc r
  have best := entry.on su.start.rack (rg.tips y) at₁ r win
  let L := Gate.rows (keepAt u₁ mask) ∩ Pipe.plus a₁.g a₁.H ∩ a₁.H
  obtain ⟨i,rfl,h⟩ := start.accept rg su.start at₁ r y veto best.2.1
  exact ⟨a₁,_,_,_,_,Q,i,l[j],P₀ ∩ L,L,pr.one_step ev su.start,su,hp,hq,best.1,h₁,
    h,entry.transfer su.motion.stride.past,inter_subset_right,state.1,state.2⟩

theorem Scope.fail
    (veto : ∀ j < Gate.tests u₁.d.1, Gate.denied (Cargo.panel u₁.c) D' u₁.d.1 j) :
    Scope K rank o a h W u₁.S :=
  Scope.march f w (.refl d f.stop.rack.packed.layout.short) r veto


end NR15.Root.Board
