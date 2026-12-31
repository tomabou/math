import NR53.IndexStack

/-! Initialize depth zero from the charged stable-address ledger. Later writes take place strictly above the current cell. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover Front Phys
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p : ℕ} {x y : Cabinet F}
  {M : Finset (Fin n)} {s π : Fin n → ℤ} {i j : Fin n} {h : ℕ} {X : Set (Fin n)}
  {A : Tagged F (Fin n) (Fin p)}
  {U H : Type} [Fintype U] [Fintype H] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n} {k : H}
  {Q : H → Tagged F (Fin n) (Fin p)} {α : Fin n → Fin p → Prop}
  {I : Type*} {T : I → ℝ}
namespace IndexStack
variable {d : IndexStack F}

def extend (n : ℕ) (l : Ledger F) : IndexStack F :=
  (l.1,tab (fun _ => vacantSlot) n (fun i => fun _ => l.2.1 i),l.2.2)

def seed (F : Type) [Field F] (n p : ℕ) (owner tip : Mem ℕ) :=
  extend n (initialLedger F n p owner tip)

theorem start_at {owner tip : Mem ℕ} {a : Fin p}
    (b : Function.Injective (fun k : Fin p => owner (tip k.val)))
    (e : owner (tip a.val) = j.val) :
    (seed F n p owner tip).2.1 j.val 0 = Slot.single (false,a.val,tip a.val) := by
  simp only [seed,extend,tab_in _ _ j.isLt]
  exact origin_at b e

theorem paid_seed (a : I → StartArray) (b : Budget T)
    (n : ∀ i, ((a i).1.1:ℝ) ≤ T i) (p : ∀ i, ((a i).1.2:ℝ) ≤ T i) :
    Paid F a (fun i => seed F (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2) T := by
  have z := origin_cost (F:=F) a b n p
  have u := Paid.input.fst.fst.pair z
  have x := Fixed.var (F:=F) (X:=ℕ × Ledger F)
  have y := Fixed.var (F:=F) (X:=(ℕ × Ledger F) × ℕ)
  have w := u.seq (x.fst.payTab (Bind.fix_single Bind.fix_ptr).empty
    (y.fst.snd.snd.fst.get y.snd).empty _ b n)
  exact z.fst.pair (w.pair z.snd.snd)

end IndexStack

end NR53.Packing
