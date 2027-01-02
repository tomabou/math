import NR53.WideLabPullMiddle
import NR53.WideLabHandUndo
import NR53.WideLabPassagePay

/-! Right multiplication by the preprocessed disjoint product takes one rectangular matrix product. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}
variable {d : Desk F} {w₀ : J → Desk F}
variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}
open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}
open Elim
variable {M₀ : Form F (Fin (span n) → F)} {y₁ y₂ : Fin (span n)}
variable {y₀ : Flank F} {u₀ : Refinement F} {Y₁ : J → Flank F}
  {a₀ : J → Refinement F} {δ : ℝ}
namespace Pull
variable {b₁ : ℕ} {rows : Grid F} {r₁ : Dual F (Fin (span n) → F)}
  {f₁ : Dual F (Fin m → F)} {u₁ : Shift F}
open Replace Replace.Passage
variable {E : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {M₁ : (Fin n → F) →ₗ[F] (Fin n → F)} {u₂ : Factors F}
  {mp : Hand.Mix F} {a₃ : Ids}

def right (x : Feed F) (g : Grid F) :=
  let y := wide (catchJob x g) (Passage.width x)
  rectangle (Passage.size x) (Passage.width x) (fun p j => g p j + y p j)

theorem right_rep (h : Press n u₂ E) (w : board.1 = span n)
    (p : i₁ < a₃.1) (r : Represents rows i₁ r₁) :
    Represents (right ((Hand.cap n u₂,board),a₃) rows) i₁
      (r₁.comp (Hand.up E)) := by
  intro l
  have y : i₁ < Passage.size ((Hand.cap n u₂,board),a₃) :=
    lt_of_lt_of_le p (Nat.le_add_left ..)
  have t : l.val < Passage.width ((Hand.cap n u₂,board),a₃) :=
    lt_of_lt_of_le (l.isLt.trans_eq w.symm) (Nat.le_add_right ..)
  rw [LinearMap.comp_apply,← r.dot]
  simp only [right,catchJob,wide,rectangle_in _ y t,dot,Hand.up_dot h]
  refine congrArg (_+·) (sum_congr rfl fun k _ => ?_)
  rw [rectangle_in _ y k.isLt,rectangle_in _ k.isLt t]
  rfl

/-! Undo the two-axis gauge change on the input columns of every test vector. -/
def reduce (x : Hand.Print F) (b : ℕ) (g : Grid F) :=
  rectangle b x.1.2.1 (fun i j =>
    let v := x.2.1 j
    v.2.1 * g i j + v.2.2 * g i v.1)

def tryRows (x : Hand.Print F) (b : ℕ) : Feed F :=
  (x.1,(b,fun _ => 0))

def last (x : Hand.Print F) (b : ℕ) (g : Grid F) :=
  reduce x b (right (tryRows x b) g)

theorem last_rep (h : Press n u₂ E) (w : board.1 = span n)
    (v : Hand.reversed n mp E M₁) (p : i₁ < b₁) (r : Represents rows i₁ r₁) :
    Represents (last (Hand.prepare n u₂ mp board) b₁ rows) i₁
      (r₁.comp (Circuit.extend (original n) M₁)) := by
  intro i
  let x := Hand.prepare n u₂ mp board
  have t := right_rep (a₃:=(b₁,fun _ => 0)) h w p r
  have b : i.val < x.1.2.1 := i.isLt.trans_eq w.symm
  obtain ⟨j,f,e⟩ := Hand.extended (u:=u₂) v w i
  change reduce x b₁ (right (tryRows x b₁) rows) i₁ i.val = _
  change (x.2.1 i.val).1 = _ at f
  rw [reduce,rectangle_in _ p b]
  dsimp only
  rw [LinearMap.comp_apply,e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,f]
  exact congrArg₂ (·+·) (congrArg (_*·) (t i)) (congrArg (_*·) (t j))

end Pull
end Ledger

end NR53.Wedge.Spin.Deferred
