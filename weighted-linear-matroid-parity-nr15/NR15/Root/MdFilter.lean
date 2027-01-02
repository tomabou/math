import NR15.Root.MdTrim
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



namespace Cut
namespace Lens

variable {J : Type*} {Λ : J → ℝ}

theorem rank_le (b : Mem Bool) (t : ℕ) : rank b t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ i ih =>
    by_cases e : b i = true
    · rw [rank_yes b i e]; omega
    rw [rank_no b i e]; omega

theorem paid_trim (a : J → Lens F × Mem ℕ) (y : ∀ i, (a i).1.stretch ≤ Λ i)
    (hot : Bool) :
    Paid F a (fun i => (a i).1.trim (fun j =>
      if hot then !(a i).1.dark (a i).2 j else (a i).1.dark (a i).2 j)) Λ := by
  let X := Lens F × Mem ℕ
  let b := fun (x : X) j => if hot then !x.1.dark x.2 j else x.1.dark x.2 j
  let m := fun i => enumerate (b (a i)) (a i).1.depth
  have t : Budget Λ := fun i => (a i).1.stretch_one.trans (y i)
  have d : ∀ i, ((a i).1.depth:ℝ) ≤ Λ i := fun i => (a i).1.depth_ok.trans (y i)
  have f : Fixed F (fun x : X × ℕ => b x.1 x.2) := by
    unfold b
    cases hot <;> circuit
  have z : Paid F a m Λ := Fixed.enumerate (n:=fun x : X => x.1.depth) (by circuit) f a t d
  apply (Paid.input.pair z).seq
  let c := fun i => (a i,m i)
  let Y := X × Ids
  have e : ∀ i, ((m i).1:ℝ) ≤ Λ i := fun i =>
    le_trans (Nat.cast_le.mpr (rank_le _ _)) (d i)
  have v : Fixed F (fun x : Y => x.2.1) := by circuit
  have p : Fixed F (fun x : Y => ((0,(fun _ => 0),0,0,fun _ => false) : Replace.Directive)) :=
    by circuit
  have k : Fixed F (fun x : Y × ℕ => x.1.1.1.tape.2.1.2 (x.1.2.2 x.2)) := by circuit
  have u : Fixed F (fun x : Y => (fun _ => 0 : Mem F)) := by circuit
  have w : Fixed F (fun x : Y × ℕ => x.1.1.1.tape.2.2 (x.1.2.2 x.2)) := by circuit
  have j : Paid F c c Λ := Paid.input
  exact j.snd.fst.pair ((j.fst.fst.fst.fst.pair
    (v.payTab p k c t e)).pair (v.payTab u w c t e))

theorem paid_split (a : J → Vote F) (y : ∀ i, (a i).1.money ≤ Λ i) :
    Paid F a (fun i => ((a i).1.activeTape (a i).2,(a i).1.coldTape (a i).2,
      (a i).1.cover (a i).2)) Λ := by
  have k := paid_query (F:=F) a y
  let g := fun i => ((a i).1,query (a i))
  have u : Paid F a g Λ := Paid.input.fst.pair k
  have m : ∀ i, (g i).1.stretch ≤ Λ i := fun i => (a i).1.money_high.trans (y i)
  exact (u.seq (paid_trim g m true)).pair ((u.seq (paid_trim g m false)).pair k)

end Lens
end Cut
end NR53.Wedge.Spin.Deferred.Nested
