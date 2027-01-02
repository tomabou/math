import NR15.Root.DecayRefill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tend
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Hall Cargo
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T X Q D U : Finset I}
    {h k d : I → I} {χ : I → Bool} {ρ : I → ℕ} {x y z : I} {i j n : ℕ}
    {R V H P J : Finset ℕ} {e e' : ℕ → Role I F} {t : Bool → I}


variable {f a : I → F}

open Display Carrier
variable {Z A A₁ W : Finset I} {Y : ℕ → Finset I} {v : ℕ → I → F}
    {D₀ : Port.Factors F} {r : ℕ → ℕ} {o : I → ℕ} {L : Mem Bool} {f₀ f₁ : Mem ℕ}
    {c₀ c₁ : Cargo.Canvas F} {s s₁ s₂ : Stack} {m l p q p₁ q₁ X₀ r₀ N : ℕ}
    {E : Gate.Board} {b b' : Cards F} {ε : ℝ} {δ : 0 < ε}
    {ℒ : Grid F} {z₀ : Carrier.Notes F} {desk : Cargo.Desk F}
    {permit : ℕ → Finset I → Prop} {J₁ : Job F (TF.Request F) (Loom.Package F)}

def push (b : Book) (i : ℕ) :=
  if (decide (b.2 i < b.1.1) && decide (b.1.2 (b.2 i) = i)) then b else Book.push b i

theorem push_spec {b : Book} (p : Book.Good b H) (i : ℕ) : Book.Good (push b i) (insert i H) := by
  by_cases m : i ∈ H
  · obtain ⟨h,y⟩ := p.rank m
    simp [push,h,y,insert_eq_of_mem m,p]
  have t : ¬(b.2 i < b.1.1 ∧ b.1.2 (b.2 i) = i) := by
    rintro ⟨h,y⟩
    exact m (y ▸ p.lists.get h)
  simpa only [push,Bool.and_eq_true,decide_eq_true_eq,t,ite_false] using p.push m

abbrev Parcel := (Mem ℕ × Mem Bool × Mem ℕ) × Stack
def take (x : Parcel) (i : ℕ) :=
  decide (x.1.1 i ≠ i) && x.1.2.1 i && decide (x.1.2.2 i ≠ i)
def append (x : Parcel) (i : ℕ) (b : Book) :=
  let j := x.2.2 i
  if take x j then push (push b j) (x.1.2.2 j) else b
def collect (x : Parcel) : ℕ → Book
  | 0 => Book.zero
  | n+1 => append x n (collect x n)
def gather (x : Parcel) := (collect x x.2.1).1

theorem quick_gather : Quick F (fun x : Parcel => x.2.1) gather := by
  have h : Quick F (fun x : Parcel => x.2.1) (fun x => collect x x.2.1) := by
    apply Quick.loop (d:=fun _ => 0) (s:=collect)
      (r:=fun x => append x.1.1 x.1.2 x.2) (by circuit)
    · exact Quick.fixed _ (show Fixed F (fun _ : Parcel => Book.zero) by circuit)
    · exact Quick.fixed _ (by circuit)
    · exact fun _ _ _ => rfl
    intro x; simp
  exact h.first

end NR15.Root.Tend
