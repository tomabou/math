import NR53.WideLabCircuitFlankRight
import NR53.WideLabTrialProject
import NR53.WideLabDual
import NR53.WideLabCircuitLanes

/-! Scalar coordinate representation of a pulled-back linear functional. -/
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

def Represents (rows : Grid F) (p : ℕ) (r : Dual F (Fin n → F)) :=
  ∀ i : Fin n, rows p i.val = r (axis F i)

theorem Represents.dot {r : Dual F (Fin n → F)} (w : Represents rows i₁ r) (x : Fin n → F) :
    (fun i : Fin n => rows i₁ i.val) ⬝ᵥ x = r x := by
  conv_rhs => rw [Deferred.decompose x,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  exact congrArg (fun t => x i * t) (w i)

def send (b : ℕ) (v : Shift F) (x : Grid F) :=
  rectangle b v.1.1 (fun i j => if v.2.1 j then 0 else x i (v.2.2 j))

/-! Inactive contact positions become zero. Every other value comes from the address computed by the shift. -/
theorem sent (h : Closing d e B D k σ H) (t : CutList l₀)
    (v : Represents rows i₁ r₁) (p : i₁ < b₁) (z : board.1 = span n)
    (o : Bool) :
    Represents (send b₁ (d.shift o board) rows) i₁
      (r₁.comp (marker B D o l₀).transfer) := by
  intro i
  have s : i.val < (d.shift o board).1.1 := i.isLt.trans_eq z.symm
  have q := h.wired o board
  have c := h.insertion o t.nodup (by ext; simp [t.all])
  rw [send,rectangle_in _ p s,LinearMap.comp_apply,c.read (placed ..),q.1,q.2]
  cases retire B D o i <;> simp [v (sendTo B D o i)]

def blankBoard (n : ℕ) : Flip.Board F := (span n,fun _ => false,fun _ _ => 0)
def splitRows (d : Desk F) (b : ℕ) (G : Grid F) : Refinement F :=
  (((d,blankBoard d.width),(b,fun _ => 0)),G)

/-! Apply the local transfer to every probe by the same collection of rectangular products used for physical rows. -/
theorem reshuffled (u : Closing u₀.1.desk e B D k σ H) (t : CutList l₀)
    (a : i₁ < u₀.1.list.1) (z : u₀.1.source.1 = span n)
    (v : Represents u₀.2 i₁ r₁) :
    Represents u₀.post i₁ (r₁.comp (middleStep D l₀).transfer) := by
  intro j
  let y := fun i : Fin (span n) => u₀.2 i₁ i.val
  have b : j.val < u₀.1.source.1 := j.isLt.trans_eq z.symm
  rw [Refinement.post,rectangle_in _ a b,LinearMap.comp_apply,← v.dot]
  dsimp only [Refinement.entry]
  by_cases f : u₀.1.desk.active j.val = true
  · rw [ite_eq_left f]
    obtain ⟨g,⟨j,m,rfl⟩⟩ := (u.active j).mp f
    rw [u.middle_axis t g m,incl_dot]
    let x := u₀.job (B.axis g).val
    have w : u₀.1.desk.item (original n j).val = (B.axis g).val := u.owned g j m
    have s : u₀.all (B.axis g).val = x.sheet := Refinement.at_cell (u₀:=u₀) u g
    rw [w,s]
    exact Tile.right (x:=x) (u.stored.localData g) m a
      (fun i => y (original n i)) (fun _ => rfl)
  rw [ite_eq_right f,(u.unused (fun g m => f ((u.active _).mpr ⟨g,m⟩)) l₀).1,dot_axis]

end Pull
end Ledger

end NR53.Wedge.Spin.Deferred
