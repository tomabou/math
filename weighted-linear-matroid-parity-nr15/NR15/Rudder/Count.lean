import NR15.Rudder.Points

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rudder

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Repair.Actual.Observed NR53.Phys.Reader
variable {vs : Fast.Ranges} {o : ℕ} {p : Mouth.Scale} {cap : Fin n → ℕ}
  {g : Mem ℕ} {sel : Mem Bool} {f : ℕ → Prop}

open NR15.Root.High.Logbook

open NR15.Filtered NR15.Radius NR15.Ruler NR15.Fathom
variable {file₀ : Refill.File F} {r₁ : ℕ} {sel₀ : Mem Bool}
local notation "Q₀" => Old.route (id : Fin n → Fin n) file₀ (Middle.silent F n)


def frequency (κ : Replace.Packet F) (f : ℕ → Prop) (i : Fin n) :=
  (parts κ (chosenSet κ.1 f) i).card

theorem narrow_sum (e : r ≤ n) (w : ℕ → ℕ) :
    ∑ i ∈ range r, w i = ∑ i : Fin n, if i.val < r then w i.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then w i else 0),← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

theorem sublog_size (h : Sparse.Listed n d file₀ vs)
    (w : ∀ o < file₀.count, sel o = true → f o)
    (t : ∀ k < file₀.count, ∀ i, Old.delta n file₀.tape k i ≠ 0 → i ∈ Old.area n file₀.tape k)
    (r : ℕ) (a : r ≤ n) :
    (sublog file₀ vs sel r).1 ≤ ∑ i : Fin n, if i.val < r then frequency file₀.tape f i else 0 := by
  have g : ∀ o < file₀.count, select file₀ sel r o = true → f o := by
    intro o b u
    rw [select,tab_in _ _ b,Bool.and_eq_true] at u
    exact w _ b u.1
  rw [sublog,Ruler.compact,Ruler.make_size,sum_comm,narrow_sum a]
  apply sum_le_sum
  intro i _
  split
  · exact points h g t i
  exact le_rfl

theorem ledger_size (h : Hull.Given n d N H Q κ D p₀ μ m)
    (s : ∀ k < κ.1, sel k = true ↔ f k) :
    let v := pair n d (Fathom.file n d κ) (Observed.ranges n κ D p₀) sel
    v.1.1 ≤ ∑ i : Fin n, frequency κ f i ∧
    v.2.1 ≤ ∑ i : Fin n, if i.val < d then frequency κ f i else 0 := by
  have r (l) (a : l ≤ n) := sublog_size (Fathom.listed h) (sel:=sel)
    (fun o b => (s o b).mp) (fun k t => (h.proper t).inside) l a
  have z := r n le_rfl
  simp only [Fin.isLt,ite_true] at z
  exact ⟨z,r d h.rows⟩


end NR15.Rudder
