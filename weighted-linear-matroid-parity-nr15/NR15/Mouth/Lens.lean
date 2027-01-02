import NR15.Mouth.Done

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mouth

open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}


abbrev Glass (F : Type) := (ℕ × Mem ℕ) × Mem (Pile F) × Mem ℕ

def topID (z : Glass F) (i : ℕ) (d : ℕ) :=
  let j := if d = 0 then z.1.2 i else (cell (z.2.1 i) (d-1)).2.1
  if j < z.1.1 then j else i

def topVal (z : Glass F) (i d : ℕ) := (cell (z.2.1 i) d).2.2.1

structure Reads (a : Deck F n) (g : Fin n → ℕ) (z : Glass F) : Prop where
  size : z.1.1 = n
  level : ∀ i : Fin n, z.2.2 i.val = g i
  line : ∀ i : Fin n, z.2.1 i.val = a.pole i
  root : ∀ i : Fin n, topID z i.val 0 = (a.pin i).val

def glass (n : ℕ) (z : Cabinet F) (w : Mem ℕ) : Glass F :=
  ((n,z.1.1.1.1.2.1),z.2,w)

theorem proof_glass (n : ℕ) (z : Cabinet F) (w : Mem ℕ) :
    Reads (deck n z) (fun i => w i.val) (glass n z w) := by
  refine ⟨rfl,fun _ => rfl,fun _ => rfl,?_⟩
  intro i
  simp only [topID,ite_true,glass,deck,Phys.currentPin]
  split <;> simp_all

variable {z : Glass F}

theorem Reads.id (f : Reads a g z) (i : Fin n) (d : ℕ) :
    topID z i.val d = (tip a d i).val := by
  cases d with
  | zero => exact f.root i
  | succ d =>
    simp only [topID,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,f.size,f.line,
      tip,head,tag]
    split <;> simp_all

theorem Reads.val (f : Reads a g z) (i : Fin n) (d : ℕ) :
    topVal z i.val d = coeff a d i := by rw [topVal,f.line];rfl

def name (z : Glass F) (d i : ℕ) :=
  if d < z.2.2 i then topID z i d else z.1.1

theorem Reads.inside (f : Reads a g z) (s : Closed a g) (e : d < g i) (j : Fin n) :
    name z d j.val = (tip a d i).val ↔ j ∈ zone a d i := by
  rw [name,f.level,f.id,f.size]
  split
  next h =>
    rw [Fin.val_inj]
    exact ⟨fun u => ⟨h.le.trans (s.short _),u⟩,fun u => u.2⟩
  next h =>
    exact iff_of_false (Nat.ne_of_gt (tip a d i).isLt)
      (fun u => h (s.full i _ e _ u))


end NR15.Mouth
