import NR53.WideLabCircuitScope

/-! Both contact additions are scalar per cell of the output rows. -/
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

section

namespace Desk
variable {a : X → Desk F} {b : X → Flip.Board F} {i j : X → ℕ}

theorem fixed_share (w : Fixed F a) (k : Fixed F i) (l : Fixed F j) :
    Fixed F (fun y => (a y).share (i y) (j y)) := by
  let u := fixed_width w
  exact ((((k.lt u).both (l.lt u)).both (fixed_marked w k)).both (fixed_marked w l)).both
    ((fixed_item w k).eq (fixed_item w l))

theorem fixed_due (o : Bool) (w : Fixed F a) (v : Fixed F b) (k : Fixed F i) (l : Fixed F j) :
    Fixed F (fun y => (a y).due o (b y) (i y) (j y)) := by
  let x := w.fst.fst
  let u := (x.snd.snd.snd.get (fixed_item w k)).snd
  let z := (Fixed.num 0).pair (x.snd.fst.fst.pair u)
  exact (fixed_share w k l).branch ((Fixed.bit o).branch
    (Flip.fixed_cell v k l) (Flip.fixed_cell z k l)) (.lit 0)

end Desk

def printCost (b : Flip.Board F) :=
  ((b.1:ℝ)+1) * ((enumerate b.2.1 b.1).1+1:ℝ)

theorem print_cost {q : Fin n → Bool} (h : Flip.Encodes board C q) :
    printCost board = ((n:ℝ)+1)*((tally q:ℝ)+1) := by
  rw [printCost,row_number h.size h.color,h.size]

theorem pay_decorate (o : Bool) (a : J → (Desk F × Flip.Board F) × Flip.Board F) :
    Paid F a (fun i => decorate o (a i)) (fun i => printCost (a i).2) := by
  let x := Fixed.var (F:=F) (X:=(Desk F × Flip.Board F) × Flip.Board F)
  let z := Fixed.var (F:=F) (X:=(((Desk F × Flip.Board F) × Flip.Board F) × ℕ) × ℕ)
  let r := z.fst.fst
  let y := Fixed.var (F:=F) (X:=((Desk F × Flip.Board F) × Flip.Board F) × ℕ)
  refine Circuit.paid_paint (h:=patchEntry o) (w:=fun x : (Desk F × Flip.Board F) × Flip.Board F => x.2.1) (c:=fun x => x.2.2.1)
    x.snd.fst (y.fst.snd.snd.fst.get y.snd)
    ((Desk.fixed_due o r.fst.fst r.fst.snd z.fst.snd z.snd).add
      (Flip.fixed_cell r.snd z.fst.snd z.snd)) a ?_ ?_ ?_
  · intro i
    exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  · intro i
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  intro i
  rw [printCost,mul_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)

end

/-! The visible board, first insertion, and deferred contact give the source of the first congruence. -/
theorem Closing.after_w (h₀ : Closing d e B D k σ H) (t : CutList l₀)
    {Z : Form F (Fin (span n) → F)}
    (y : Flip.Encodes board (physical Z) (stageColor d.screen B D)) :
    Flip.Encodes (decorate false ((d,board),board))
      (physical ((formStep D l₀).add Z)) (stageColor d.screen B D) := by
  refine decorated y ((h₀.form_preserves t.nodup).add y.graded) ?_
  intro i j
  rw [Circuit.Part.pass (Q:=formStep D l₀) (passive _ _),h₀.new_charges t]

def firstBoard (d : Desk F) := (d.shift true d.screen.outBoard).result

def atop (d : Desk F) := decorate false ((d,firstBoard d),firstBoard d)

def upperMap (B : Base V n) (D : V → Act F n) (l : List V)
    (e : Fin m ↪ Fin n) (H : Form F (Fin m → F)) :=
  (marker B D true l).add (initial e H)

def joined (B : Base V n) (D : V → Act F n) (l : List V)
    (e : Fin m ↪ Fin n) (H : Form F (Fin m → F)) :=
  (formStep D l).add (upperMap B D l e H)

theorem Closing.screened (h₀ : Closing d e B D k σ H)
    (t : CutList l₀) :
    Flip.Encodes (atop d) (physical (joined B D l₀ e H)) (stageColor d.screen B D) :=
  h₀.after_w t (h₀.inserted true t.nodup (by ext; simp [t.all]) h₀.table.initial)

end Ledger

end NR53.Wedge.Spin.Deferred
