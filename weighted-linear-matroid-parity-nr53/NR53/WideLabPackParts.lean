import NR53.TileSlices

/-! Partition a finite stream by an arbitrary mask of final positions. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Pack
open Finset Matrix Skew Front Nested Postorder.Split Postorder.Split.Pages
open Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {i j k l n m o t r b a q : ℕ} {ι : Type*} {T : ι → ℝ}
  {p : Mem ℕ} {d v : Table} {f f₀ f₁ : Mem Bool} {w : Ids}

def final (w : Ids) : Table :=
  (w.1, tab (0,0) (w.1+1) (fun i => (i, prior w i)))
def marks (n : ℕ) (f : Mem Bool) := (range n).filter (fun i => f i = true)
def parts (n : ℕ) (f : Mem Bool) := final (enumerate f n)

def Stops (n : ℕ) (f : Mem Bool) := ∀ i, i+1 = n → f i = true

theorem parts_count (n : ℕ) (f : Mem Bool) : (parts n f).1 = (marks n f).card := by
  change (enumerate f n).1 = _
  have x := enumerate_spec f n
  let u := fun i : Fin (enumerate f n).1 => (enumerate f n).2 i.val
  have e : univ.image u = marks n f := by
    ext i
    simp only [mem_image,mem_univ,true_and,marks,mem_filter,mem_range]
    constructor
    · rintro ⟨i,rfl⟩
      exact x.valid i.val i.isLt
    rintro ⟨a,b⟩
    obtain ⟨k,t,r⟩ := x.all i a b
    exact ⟨⟨k,t⟩,r⟩
  have j : Function.Injective u := by
    intro i j r
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact False.elim ((enum_lt f n h j.isLt).ne r)
    · exact Fin.ext h
    exact False.elim ((enum_lt f n h i.isLt).ne' r)
  rw [← e,card_image_of_injective _ j,card_univ,Fintype.card_fin]

theorem cut_final (h : j ≤ w.1) : Postorder.Split.cut (final w) j = prior w j := by
  simp only [Postorder.Split.cut,final,tab_in _ _ (Nat.lt_succ_of_le h)]

theorem tip_final (h : j < w.1) : tip (final w) j = w.2 j := by
  rw [tip,cut_final h,prior_succ,Nat.add_sub_cancel]

theorem last (s : Stops n f) : Postorder.Split.cut (parts n f) (parts n f).1 = n := by
  let w := enumerate f n
  change Postorder.Split.cut (final w) w.1 = _
  rw [cut_final le_rfl]
  have u : prior w w.1 ≤ n := by
    rw [prior]
    split
    · exact Nat.zero_le _
    exact ((enumerate_spec f n).valid (w.1-1) (by change _ < w.1;omega)).1
  by_contra t
  have h : n-1 < n := by omega
  obtain ⟨i,b,y⟩ := (enumerate_spec f n).all _ h (s _ (by omega))
  change i < w.1 at b
  change w.2 i = _ at y
  have z : w.2 i ≤ w.2 (w.1-1) := by
    rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt b) with m|m
    · rw [m]
    exact (enum_lt f n m (by change _ < w.1;omega)).le
  rw [prior,ite_eq_right (by omega)] at t u
  omega

end NR53.Wedge.Spin.Deferred.Ledger.Pack
