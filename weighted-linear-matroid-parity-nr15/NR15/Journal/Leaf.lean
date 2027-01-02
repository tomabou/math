import NR15.Volume.Send

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Journal

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


open NR15.Mouth NR15.Avenue
variable {P : Ridge.Layer n → Prop} {E : Finset ℕ} {r₀ : Stroke F n} {N R H D h : ℕ}
variable {K V J U : ℕ} {δ : ℝ}

variable {G : Matrix (Fin n) (Fin n) F} {z₀ z₁ : Glass F} {price : Mem ℤ}
  {A : Grid F} {Y : ℕ → Fin n → F}

open NR53.Front NR53.Phys NR15.Volume
variable {z z' z'' : Cabinet F} {m₀ m₁ m₂ : Mem ℕ}
 {ι : Type*} {T : ι → ℝ} {G₁ G₂ : Matrix (Fin n) (Fin n) F}


def leaves (n : ℕ) (z : Cabinet F) :=
  tab (0:ℤ) n fun i =>
    let j := z.1.1.1.1.2.1 i
    (z.2 i).cash i (if j < n then j else i) (z.1.1.1.2 i)

theorem leaf_at (s₀ : Sums (deck n z)) (i : Fin n) : leaves n z i.val = leafPrice n z i := by
  rw [leaves,tab_in _ _ i.isLt]
  have y : (if z.1.1.1.1.2.1 i.val < n then z.1.1.1.1.2.1 i.val else i.val) =
      (currentPin n z i).val := by
    unfold currentPin
    split <;> simp_all
  dsimp only
  rw [y]
  exact (s₀ i).cash_eq (currentPin n z i) (z.1.1.1.2 i.val)

theorem pay_leaves (v : ι → ℕ × Cabinet F) (b₀ : Budget T)
    (r₁ : ∀ i, ((v i).1:ℝ) ≤ T i) :
    Paid F v (fun i => leaves (v i).1 (v i).2) T := by
  have y := Fixed.var (F:=F) (X:=ℕ × Cabinet F)
  have x := Fixed.var (F:=F) (X:=(ℕ × Cabinet F) × ℕ)
  have q := x.fst.snd
  have j := q.fst.fst.fst.fst.snd.fst.get x.snd
  have g := (j.lt x.fst.fst).by_test j x.snd
  exact y.fst.payTab (.int 0)
    (Pile.fixed_cash (q.snd.get x.snd) x.snd g (q.fst.fst.fst.snd.get x.snd)) v b₀ r₁


end NR15.Journal
