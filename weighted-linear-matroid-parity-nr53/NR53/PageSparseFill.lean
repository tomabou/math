import NR53.PageSparseSeek

/-! Store one pivot per output row, then write only locations returned by the searches. Later writes always agree with earlier ones. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}
open Phys.Bands
namespace Pages
namespace Compressed
variable {lit : Mem Bool} {d₀ : ℕ}

open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}

variable {U : List (Fin x.width)} {δ : ℝ}

open Replace
variable {z' : Record F} {i₀ : Fin x.width}
variable {y₀ : Draft F}

def seed (y : Draft F) (o : ℕ) : Mem F :=
  if decide (pin y o < y.1.width) then store (fun _ => 0) (pin y o) 1 else (fun _ => 0)

def emptyGrid (y : Draft F) : Grid F := tab (fun _ => 0) y.1.count (seed y)

def write (y : Draft F) (b : Grid F) (o i : ℕ) : Grid F :=
  if decide (o < y.1.count) && decide (i < y.1.width) then
    store b o (store (b o) i (readCell y o i))
  else b

def target (y : Draft F) (t : ℕ) :=
  whereAt y (t/y.1.width) (t%y.1.width)

def fill (y : Draft F) :=
  scan (emptyGrid y) (fun t b => write y b (target y t) (t%y.1.width))

def length (y : Draft F) := y.2.1.1*y.1.width

def cells (y : Draft F) := fill y (length y)

def ideal (y : Draft F) := rectangle y.1.count y.1.width (readCell y)

theorem write_keep (y : Draft F) (b : Grid F) (u v : ℕ) (h : b o i = ideal y o i) :
    write y b u v o i = ideal y o i := by
  rw [write]
  split
  next a =>
    obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
    by_cases p : o = u
    · subst u
      rw [store_same]
      by_cases q : i = v
      · subst v
        rw [store_same,ideal,rectangle_in _ (of_decide_eq_true c) (of_decide_eq_true d)]
      rw [store_other _ _ q];exact h
    rw [store_other _ _ p]
    exact h
  exact h

theorem keep (y : Draft F) (u : t ≤ j) (a : fill y t o i = ideal y o i) :
    fill y j o i = ideal y o i := by
  induction j,u using Nat.le_induction with
  | base => exact a
  | succ j u h => exact write_keep y _ _ _ h

theorem record (y : Draft F) (h : o < y.1.count) (g : i < y.1.width)
    (u : k < y.2.1.1) (p : whereAt y k i = o) : cells y o i = ideal y o i := by
  let l := i+y.1.width*k
  have a : l+1 ≤ length y := by
    have d := Nat.mul_le_mul_left y.1.width u
    rw [Nat.mul_succ,Nat.mul_comm _ y.2.1.1] at d
    unfold l length
    omega
  have b : l / y.1.width = k := by
    rw [show l = i+y.1.width*k by rfl,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt g,zero_add]
  have c : l % y.1.width = i := by rw [show l = i+y.1.width*k by rfl,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt g]
  apply keep y a
  change write y (fill y l) (target y l) (l%y.1.width) o i = _
  rw [target,b,c,p,write,ite_eq_left (by simp [h,g]),store_same,store_same,ideal,rectangle_in _ h g]

end Compressed
end Pages
end NR53.Postorder.Split
