import NR15.Root.MdSortMoves
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Match
open NR15.Compact NR15.Spur NR15.Filtered
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H M Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


variable {p : Index} {χ : Fin n → Bool} {V : Grid F} {X : Grid F × Grid F}

def spool (n : ℕ) (p : Index) (V : Grid F) : Grid F × Grid F :=
  (rectangle (count p.1) n fun i j => V (entry p i) (entry p j),
   rectangle n (count p.1) fun j i => V (entry p i) (entry p j))

def half (n : ℕ) (p : Index) (X : Grid F × Grid F) :=
  rectangle (count p.1) n fun i j => X.1 i (back p j)

def unspool (n : ℕ) (p : Index) (X : Grid F × Grid F) :=
  tab (fun _ => 0) n fun i => half n p X (back p i)

def Lined (χ : Fin n → Bool) (K : Matrix (Fin n) (Fin n) F) (V : Grid F) :=
  ∀ i j : Fin n, χ i = true → V i.val j.val = K i j

namespace Correct
variable (h : Correct n p) (cl : ∀ i : Fin n, mask p.1 i.val = χ i)
include h cl
local notation "ρ" => h.renumber

theorem spooled (v : Lined χ K V) :
    Handoff.Twin (count p.1) n (K.submatrix (ρ) (ρ)) (spool n p V) := by
  constructor
  · intro i j r l
    unfold spool
    dsimp only
    rw [rectangle_in _ r l]
    exact v (ρ i) (ρ j) ((cl _).symm.trans ((h.valid i.isLt).2.1.mpr r))
  intro i j l r
  unfold spool
  dsimp only
  rw [rectangle_in _ l r]
  exact v (ρ j) (ρ i) ((cl _).symm.trans ((h.valid j.isLt).2.1.mpr r))

theorem unspooled (v : Handoff.Twin (count p.1) n (K.submatrix (ρ) (ρ)) X) :
    Lined χ K (unspool n p X) := by
  intro i j e
  have u : ((ρ).symm i).val < count p.1 := (h.valid ((ρ).symm i).isLt).2.1.mp (by
    rw [h.numbered,Equiv.apply_symm_apply,cl,e])
  rw [unspool,tab_in _ _ i.isLt,half,h.located,rectangle_in _ u j.isLt,h.located,
    v.fst _ _ u ((ρ).symm j).isLt,submatrix_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end Correct

def Room (n d : ℕ) (t : ℝ) : Prop := (n:ℝ) ≤ t ∧ (d:ℝ) ≤ t ∧ (d:ℝ)*n ≤ t

omit [NeZero n] in
theorem Room.rot {t : ℝ} (h : Room n d t) : Room d n t :=
  ⟨h.2.1,h.1,by rw [mul_comm];exact h.2.2⟩

abbrev Batch (F : Type) := ℕ × Index × Replace.Packet F

theorem pay_convert (a : ι → Batch F) (h : Budget S) (u : ∀ i, 0 < (a i).1)
    (t : ∀ i, Room (a i).1 (a i).2.2.1 (S i)) :
    Paid F a (fun i => convert (a i).1 (a i).2.1 (a i).2.2) S := by
  let D := fun i => (a i).2.2.1
  let U := fun i => ((a i).1:ℝ)
  have q : Budget U := Budget.of_nat u
  have z : ∀ i, D i * U i ≤ (↑(1:ℕ):ℝ) * S i := by
    intro i
    rw [Nat.cast_one,one_mul]
    exact (t i).2.2
  have w := Paid.input (F:=F) (a:=a) (T:=S)
  have base₀ : Fixed F (fun _ : Batch F => ((0,fun _ => 0,0,0,fun _ => false) :
    Replace.Directive)) := by circuit
  have base₁ : Fixed F (fun _ : Batch F => (fun _ : ℕ => (0:F))) := by circuit
  refine w.snd.snd.fst.pair ((w.fst.pair (Paid.tabulate (n:=D) h q 1 z w.snd.snd.fst
      (base₀.paid a h) ?_)).pair (Paid.tabulate (n:=D) h q 1 z w.snd.snd.fst
      (base₁.paid a h) ?_))
  · let b := fun j : Tick D => (a j.1,j.2.val)
    let L := Batch F × ℕ
    have y : Fixed F (fun x : L =>
        back x.1.2.1 (x.1.2.2.2.1.2 x.2).1) := by circuit
    have f : Fixed F (fun x : L =>
        ((x.1.2.2.2.1.2 x.2).2.2.1,(x.1.2.2.2.1.2 x.2).2.2.2.1)) := by circuit
    have g : Fixed F (fun x : L × ℕ =>
        (x.1.1.2.2.2.1.2 x.1.2).2.2.2.2 (entry x.1.1.2.1 x.2)) := by circuit
    have q' := q.pull (fun j : Tick D => j.1)
    have r := f.paid b q'
    exact (y.paid b q').pair (((Fixed.int 0).empty.paid b q').pair
      (r.fst.pair (r.snd.pair (Fixed.left.fst.payTab (.bit false) g b q' (fun _ => le_rfl)))))
  have g : Fixed F (fun x : (Batch F × ℕ) × ℕ =>
      x.1.1.2.2.2.2 x.1.2 (entry x.1.1.2.1 x.2)) := by circuit
  have z' : Fixed F (fun _ : Batch F × ℕ => (0:F)) := by circuit
  exact Fixed.left.fst.payTab z' g (fun j : Tick D => (a j.1,j.2.val))
    (q.pull (fun j : Tick D => j.1)) (fun _ => le_rfl)

theorem pay_spool (a : ι → ℕ × Index × Grid F) (h : Budget S)
    (t : ∀ i, Room (a i).1 (count (a i).2.1.1) (S i)) :
    Paid F a (fun i => spool (a i).1 (a i).2.1 (a i).2.2) S := by
  let U := ℕ × Index × Grid F
  have u : Fixed F (fun x : U => count x.2.1.1) := by circuit
  have v : Fixed F (fun x : (U × ℕ) × ℕ =>
    x.1.1.2.2 (entry x.1.1.2.1 x.1.2) (entry x.1.1.2.1 x.2)) := by circuit
  have w : Fixed F (fun x : (U × ℕ) × ℕ =>
    x.1.1.2.2 (entry x.1.1.2.1 x.2) (entry x.1.1.2.1 x.1.2)) := by circuit
  exact (u.payRect .left v a h (fun i => ⟨(t i).2.1,(t i).1,(t i).2.2⟩)).pair
    (Fixed.left.payRect u w a h (fun i => ⟨(t i).1,(t i).2.1,(t i).rot.2.2⟩))

theorem pay_unspool (a : ι → ℕ × Index × Grid F × Grid F) (h : Budget S)
    (t : ∀ i, Room (a i).1 (count (a i).2.1.1) (S i)) :
    Paid F a (fun i => unspool (a i).1 (a i).2.1 (a i).2.2) S := by
  let U := ℕ × Index × Grid F × Grid F
  have u : Fixed F (fun x : U => count x.2.1.1) := by circuit
  have v : Fixed F (fun x : (U × ℕ) × ℕ =>
    x.1.1.2.2.1 x.1.2 (back x.1.1.2.1 x.2)) := by circuit
  have w := u.payRect .left v a h (fun i => ⟨(t i).2.1,(t i).1,(t i).2.2⟩)
  have r : Fixed F (fun x : ((U × Grid F) × ℕ) =>
    x.1.2 (back x.1.1.2.1 x.2)) := by circuit
  have z : Fixed F (fun _ : U × Grid F => (fun _ : ℕ => (0:F))) := by circuit
  exact (Paid.input.pair w).seq
    (Fixed.left.fst.payTab z r _ h (fun i => (t i).1))

end NR15.Root.Match
