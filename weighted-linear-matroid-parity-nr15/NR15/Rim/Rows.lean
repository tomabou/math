import NR15.Rim.Push
import NR53.SumTab
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rim

open NR15.Mouth
open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}
variable {z : Glass F} {f : Mem ℤ} {α : Mem ℕ}
variable {s : Guide F}
variable {r₀ : Bool}


def rowFee (r : Bool) (s : Guide F) (b d i : ℕ) : ℕ :=
  1 + (if useRow r s d i then 1 else 0)*b

def turnFee (r : Bool) (s : Guide F) (u b d : ℕ) :=
  1 + ∑ i ∈ range u, rowFee r s b d i

abbrev Args (F : Type) := ((ℕ × ℕ) × ℕ) × Guide F × Grid F

theorem pay_rows (r : Bool) (v : ι → Args F × ℕ) :
    Paid F v (fun i => let a := (v i).1
      row r a.2.1 a.1.1.2 a.1.2 a.2.2 (v i).2)
      (fun i => let a := (v i).1
        (rowFee r a.2.1 a.1.1.2 a.1.2 (v i).2 : ℝ)) := by
  let y := fun i => useRow r (v i).1.2.1 (v i).1.1.2 (v i).2
  let T := fun i => (rowFee r (v i).1.2.1 (v i).1.1.1.2 (v i).1.1.2 (v i).2 : ℝ)
  have u : Budget T := fun _ => Nat.one_le_cast.mpr (Nat.le_add_right _ _)
  have g : Fixed F (fun z : Args F × ℕ => useRow r z.1.2.1 z.1.1.2 z.2) := by circuit
  apply Paid.split (p:=y) u (g.paid _ u)
  · have f : Fixed F (fun z : (Args F × ℕ) × ℕ =>
        rewriteCell r z.1.1.2.1 z.1.1.1.2 z.1.1.2.2 z.1.2 z.2) := by circuit
    have c := Fixed.var (X:=Args F × ℕ) (F:=F)
    have h (i : {i // y i = true}) : ((v i).1.1.1.2:ℝ) ≤ T i := by
      apply Nat.cast_le.mpr
      rw [rowFee,ite_eq_left i.property,one_mul];omega
    exact (c.fst.fst.fst.snd.payTab (.lit 0) f (fun i : {i // y i = true} => v i) (fun i => u i) h).congr
      fun i => by dsimp only;rw [row,ite_eq_left i.property]
  have g := Fixed.var (X:=Args F × ℕ) (F:=F)
  exact ((g.fst.snd.snd.get g.snd).paid (fun i : {i // y i ≠ true} => v i) (fun i => u i)).congr
    fun i => by dsimp only;rw [row,ite_eq_right i.property]

theorem pay_turn (r : Bool) (v : ι → Args F) :
    Paid F v (fun i => let a := v i
      turn r a.2.1 a.1.1.1 a.1.1.2 a.1.2 a.2.2)
      (fun i => let a := v i
        (turnFee r a.2.1 a.1.1.1 a.1.1.2 a.1.2:ℝ)) := by
  dsimp only
  have x : Budget (fun i =>
      (turnFee r (v i).2.1 (v i).1.1.1 (v i).1.1.2 (v i).1.2:ℝ)) :=
    fun _ => Nat.one_le_cast.mpr (Nat.le_add_right _ _)
  refine Paid.sumTab (n:=fun i => (v i).1.1.1)
    (f:=fun i => row r (v i).2.1 (v i).1.1.2 (v i).1.2 (v i).2.2)
    (U:=fun i j => (rowFee r (v i).2.1 (v i).1.1.2 (v i).1.2 j:ℝ)) x
    (fun _ _ _ => Nat.one_le_cast.mpr (Nat.le_add_right _ _)) 1
    ?_ Paid.input.fst.fst.fst ((Fixed.lit 0).empty.paid _ x) (pay_rows r _)
  intro i
  unfold turnFee
  push_cast
  linarith


end NR15.Rim
