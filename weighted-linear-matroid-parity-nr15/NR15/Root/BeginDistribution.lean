import NR15.Root.BeginCanvas
import NR15.Root.BeginFork
import NR15.Root.BeginIndex

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Begin
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur


variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {h : I → I} {ρ : I → ℕ} {φ : ℕ → I}
  {v : Port.View F} {B : Gate.Board} {D : Port.Factors F} {z : Carrier.Notes F}
  {R : Finset ℕ} {i j k m n b : ℕ} {mask : Mem Bool}
open Hall Pipe Display

open Cargo
open Stroll
variable {N r X : ℕ} {v₀ : Desk F} {p : ℕ → Finset I → Prop} {δ : ℝ}
    {J : Job F (TF.Request F) (Loom.Package F)}
    {A₀ : Place I F} {s : Stack}

def distribute (u : 0 < δ) (J : Job F (TF.Request F) (Loom.Package F)) :
    Job F ((Desk F × Stack) × Canvas F) (Canvas F) :=
  Job.toggle (fun x => decide (0 < x.1.2.1)) (by circuit)
    (Cargo.divide u J) (Job.step Prod.snd (by circuit))

variable (q : Open K h ρ ι χ W S N p δ X r v₀)
    (a : Rack K h ρ ι χ ∅ U W N p v₀ A₀.R A₀.V A₀.H A₀.e A₀.g A₀.c 0 0)
    (f : Display.Fits K h ∅ U W A₀.V A₀.e S)
    (l : Vault.Pointed ι S s)
    (t : tick A₀.c + S.card < cap A₀.c)
    (al : AllOrNone h S)
    (sound : TF.Sound F J)
include q a f l t al sound
theorem issue (u : 0 < δ) :
    ∃ (c : Canvas F) (R V H : Finset ℕ) (e : ℕ → Role I F) (g : ℕ → ℕ),
    (distribute u J).Runs ((v₀,s),A₀.c) c (bid v₀.1.2 X χ S+1) ∧
    Rack K h ρ ι χ S U W N p v₀ R V H e g c S.card (Spine.dark χ S).card ∧
    Cargo.Flow v₀.1.2 A₀.c c S.card (rich h χ S).card := by
  by_cases z : S.Nonempty
  · have b : 0 < s.1 := l.size.symm ▸ card_pos.mpr z
    obtain ⟨c,R,V,H,e,g,time,w,flow,_⟩ := a.divide q f t sound u al l z
    rw [empty_union,zero_add,zero_add] at w
    exact ⟨c,R,V,H,e,g,by simpa only [distribute,Job.toggle,b,decide_true,ite_true] using time,w,flow⟩
  have e := not_nonempty_iff_eq_empty.mp z
  subst S
  have r : s.1 = 0 := l.size.trans card_empty
  refine ⟨A₀.c,A₀.R,A₀.V,A₀.H,A₀.e,A₀.g,?_,?_,?_⟩
  · simp only [distribute,Job.toggle,r,lt_self_iff_false,decide_false,Bool.false_eq_true,ite_false]
    exact ⟨rfl,Nat.succ_pos _⟩
  · simpa only [Spine.dark,filter_empty,card_empty] using a
  simpa [rich] using (Cargo.Flow.refl (m:=v₀.1.2) a.packed.layout.short)

end NR15.Root.Board.Begin
