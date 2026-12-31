import NR53.PageSparseSeek
import NR53.EnumLabels

/-! Only changed axes contribute to the price correction. Their increasing index list is constructed once for all flags. -/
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

def marked (x : Job F) := enumerate x.changed x.width

def sparseSpent (x : Job F) (a : Ids) (o : ℕ) :=
  scan (0:ℤ) (fun j s => s + if (x.flags o).2.2.2.2 (a.2 j) then x.price (a.2 j) else 0) a.1

theorem spent_at (x : Job F) (o n : ℕ) :
    sparseSpent x (enumerate x.changed n) o =
      scan (0:ℤ) (fun i s => s + if x.active o i then x.price i else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let a := enumerate x.changed n
    let f := fun (i : ℕ) (s : ℤ) => s + if (x.flags o).2.2.2.2 i then x.price i else 0
    change sparseSpent x (if x.changed n then pushId n a else a) o =
      _ + if x.active o n then x.price n else 0
    rw [← ih,Job.active]
    by_cases c : x.changed n = true
    · have e : scan (0:ℤ) (fun j => f ((pushId n a).2 j)) a.1 = sparseSpent x a o := by
        suffices h : ∀ k ≤ a.1, scan (0:ℤ) (fun j => f ((pushId n a).2 j)) k =
            scan (0:ℤ) (fun j => f (a.2 j)) k from h a.1 le_rfl
        intro k w
        induction k with
        | zero => rfl
        | succ k hk =>
          rw [scan,scan,hk (by omega)]
          change f (store a.2 a.1 n k) _ = _
          rw [store_other _ _ (by omega : k ≠ a.1)]
      rw [ite_eq_left c,c,Bool.true_and]
      change f ((pushId n a).2 a.1) (scan (0:ℤ) (fun j => f ((pushId n a).2 j)) a.1) = _
      rw [e]
      simp only [pushId,store_same];rfl
    simp [c,a]

theorem spent_eq (x : Job F) (o : ℕ) : sparseSpent x (marked x) o = x.spent o :=
  spent_at x o x.width

theorem marked_count (v : ValidInput lit x U) : (marked x).1 = U.length := by
  obtain ⟨_,_,_,_,_,_,_,_,u,_⟩ := v.licensed
  exact ((enumerate_spec x.changed x.width).named (P:=U.toFinset)
    (fun i => by rw [List.mem_toFinset]; exact (u.readable.flip i).symm)
    (List.toFinset_card_of_nodup u.unique)).1

end Compressed
end Pages
end NR53.Postorder.Split
