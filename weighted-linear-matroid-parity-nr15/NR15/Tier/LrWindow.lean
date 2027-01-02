import NR15.Tier.SeStepper
import NR15.Tier.SyCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair Matrix Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d u v N H Q : ℕ}
  {i j : Fin n} {Y : Type} {κ : Replace.Packet F} {m : Mem Bool} {μ : Fin n → Prop}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ} {α : ι → Y}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool} {y : ι → Schedule}
  {n₀ d₀ a₀ b₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {m₀ : ι → Bool}
  {w : ι → Mem ℤ} {X : ι → Grid F} {s : ι → Ids}


abbrev Batch (F : Type) :=
  (((Replace.Packet F × Mem ℤ) × Ids) × ((ℕ × ℕ) × ℕ × ℕ)) × Bool × Grid F

def make (a : Batch F) := frame a.1.1.1.1 a.1.1.1.2 a.1.1.2
  a.1.2.1.1 a.1.2.1.2 a.1.2.2.1 a.2.1 a.2.2

def dirs (a : Batch F) := directory a.1.1.1.1 a.1.2.1.2 a.1.2.2.2

theorem pay_frame (a : ι → Batch F) (q : Budget S)
    (p : ∀ i, Shear.area (a i).1.2.1.2 (a i).1.1.2.1 ≤ S i) :
    Paid F a (fun i => (dirs (a i),make (a i))) S := by
  let P := Batch F
  have v := Fixed.var (F:=F) (X:=P)
  have s₀ := v.fst.fst.snd
  have A := v.fst.snd.fst.snd
  have z := fun i => Shear.area_ok (a i).1.2.1.2 (a i).1.1.2.1
  have u := fun i => (z i).1.trans (p i)
  have l := fun i => (z i).2.1.trans (p i)
  have c : Fixed F (fun x : (P × ℕ) × ℕ =>
      gain x.1.1.2.1 (raw x.1.1.1.1.1.1 (cursor x.1.1.1.1.2 x.1.1.2.1 x.2) x.1.2)) :=
    by wireStep
  have r := A.payRect s₀.fst c a q fun i => ⟨u i,l i,(z i).2.2.trans (p i)⟩
  have g : Fixed F (fun x : P × ℕ =>
      anchor x.1.1.1.1.1 x.1.1.2.1.2 (cursor x.1.1.1.2 x.1.2.1 x.2)) := by wireStep
  have k := s₀.fst.payTab (.num 0) g a q l
  have f : Fixed F (fun x : P × ℕ => feeBand x.1.1.1.1.1 x.1.1.1.1.2
        (cursor x.1.1.1.2 x.1.2.1 x.2)) := by simp only [feeBand,two_mul];wireStep
  have b := s₀.fst.payTab ((Fixed.int 0).pair (Fixed.int 0)) f a q l
  have w : Fixed F (fun x : P × ℕ =>
      decide (x.2 = 0) || places x.1.1.1.1.1 x.1.1.2.2.2 x.2) := by wireStep
  have d₀ := A.payTab (.bit false) w a q u
  have t := (d₀.pair (A.paid a q)).seq (Compact.pay_build _ q u)
  have b₀ : Fixed F (fun x : P => (((x.1.2.1.2,x.1.2.2.1),x.1.1.2.1,x.1.2.1.1),
    (fun _ : ℕ => (0:ℤ)),x.2.2)) := by wireStep
  have u₀ := b₀.paid a q
  exact t.pair (u₀.fst.pair ((k.pair r).pair ((u₀.snd.fst.pair b).pair u₀.snd.snd)))

end NR15.Spur

