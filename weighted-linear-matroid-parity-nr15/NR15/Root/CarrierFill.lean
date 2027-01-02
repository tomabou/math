import NR15.Root.CarrierReady

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carrier
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Vault Wires
variable {X F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {l m n j k a : ℕ} {s : Stack} {T : Finset ℕ}
    {A B : Mem F} {y : Wires.Result F} {v : Wires.Schedule F}
variable {S U Q : Finset I} {e : I → ℕ} {χ : I → Bool}
    {W : Flag.Sequence I F} {h : I → I} {K : Matrix I I F}
    {α : Bool} {f g : I → F} {ρ : I → ℕ} {Z : ℕ}
variable {U₀ V₀ : Grid F} {q p : ℕ} {d : Port.Factors F}
variable {C : Mem (ℕ × Wires.Result F)} {h₀ : ℕ → Finset I → Prop} {r t : ℕ}
variable {z : Notes F} {doA : Bool}

abbrev Refill (F : Type) := ((ℕ × Stack) × Bool) × Port.Factors F × Notes F

def refill (m : ℕ) (s : Stack) (b : Bool) (d : Port.Factors F) (z : Notes F) : Refill F :=
  (((m,s),b),d,z)

def fillA (F : Type) [Field F] [DecidableEq F] : Job F (Refill F) (Grid F) :=
  Job.toggle (fun x => x.1.2) (by circuit)
    ((Job.step (fun x => (((x.2.2.1.2,x.1.1),x.2.2.1.1),Port.base x.2.1)) (by circuit)).seq
      (Job.cycle (main F)))
    (Job.step (fun x => x.2.2.2.1) (by circuit))

theorem quick_cut :
    Quick F (fun x : Refill F => (Port.width x.2.1+1)*(x.1.1.1+1))
      (fun x => cutGrid x.1.1.1 (Port.width x.2.1) (Port.right x.2.1)) :=
  quick_rect (by circuit) (by circuit) (by circuit) (fun _ => le_rfl)

def fillR (F : Type) [Field F] [DecidableEq F] : Job F (Refill F) (Grid F) :=
  ((Job.fast _ _ (quick_cut (F:=F))).along (fun x => x) (by circuit)).seq <|
    (Job.step (fun x => (((x.1.2.2.1.2,Port.width x.1.2.1,Stack.zero),x.1.2.2.1.1),x.2))
      (by circuit)).seq (Job.cycle (aux F))

def fill (F : Type) [Field F] [DecidableEq F] : Job F (Refill F) (Notes F) :=
  ((fillA F).along (fun x => x) (by circuit)).seq <|
    ((fillR F).along Prod.fst (by circuit)).seq <|
      Job.step (fun x => (x.1.1.2.2.1,x.1.2,x.2)) (by circuit)

def fee (m t : ℕ) (s : Stack) (doA : Bool) (Z p q : ℕ) :=
  1 + (t+1)*(m+1) + rate 0 t Z p q + if doA then rate m s.1 Z p q else 0

variable (u : Legal e χ m Z z.1.2 z.1.1 k p q)
include u

theorem refill_base (bs : Base e χ m s (Port.base d) h₀)
    (h : doA ≠ true → Shown e χ m m h₀ z.1.2 z.1.1 (Port.base d) z.2.1) :
    ∃ V, (fillA F).Runs (refill m s doA d z) V (fee m (Port.width d) s doA Z p q) ∧
      Shown e χ m m h₀ z.1.2 z.1.1 (Port.base d) V := by
  cases doA with
  | false => exact ⟨_,Job.branch_false rfl ⟨rfl,by unfold fee; omega⟩,h (by decide)⟩
  | true =>
    obtain ⟨V,a,b⟩ := u.main bs
    exact ⟨V,Job.branch_true rfl ⟨_,⟨rfl,by unfold fee; omega⟩,
      Job.mono _ a.run (by simp only [fee,ite_true]; omega)⟩,b⟩

end NR15.Root.Carrier
