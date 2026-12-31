import NR53.InitLabPeriodSightRows
import NR53.InitLabPeriodDriven
import NR53.InitLabPeriodExitSight
import NR53.RestitchView

/-! Crossing the threshold at one record certifies the size of its whole support. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
variable {E : Matrix (Fin n) (Fin n) F} {mask : Mem Bool}
namespace Bound
variable {D t H R T : ℕ} {len : Mem ℕ} {J : Set (Fin n)}
  {l : ℤ} {f : Fin n → F}
namespace Sight

theorem telescope (x : Refill.File F) (i : Fin n) (w : k ≤ d) (c : d ≤ o) :
    driven x i k o = driven x i k d + driven x i d o := by
  induction o,c using Nat.le_induction with
  | base => rw [driven_self,add_zero]
  | succ o b ih =>
    by_cases v : Selected x n o i
    · rw [driven_write (w.trans b) v,driven_write b v,ih]
      omega
    rw [driven_skip v,driven_skip v,ih]

theorem delta (e : (tag x n).Known o L π p s l j f B) (u : i ∈ L) :
    driven x i o x.count = l.toNat + driven x i (o+1) x.count := by
  have a : o+1 ≤ x.count := e.valid
  have b : (x.flags o).2.2.2.1 = l := e.time
  rw [telescope x i (Nat.le_succ o) a,driven_write le_rfl ((e.area i).mpr u),
    b,driven_self,add_zero]

theorem pair_bound (g : TwoAxes L) {γ : Fin n → Bool} (b : 2 ≤ H) :
    (Bands.rows γ L).card ≤ H := by
  obtain ⟨s,t,e⟩ := g
  have y : Bands.rows γ L ⊆ ({s,t} : Finset (Fin n)) := by
    intro i h
    simpa only [Finset.mem_insert,Finset.mem_singleton] using e i (Bands.in_rows.mp h).1
  have c := Finset.card_insert_le s ({t} : Finset (Fin n))
  rw [Finset.card_singleton] at c
  exact (Finset.card_le_card y).trans (c.trans b)

theorem cutoff (e : (tag x n).Known o L π p s l j f B) (u : j ∈ L)
    (v : Distance n D t x mask len) (w : Spare n D t H x mask) (b : 2 ≤ H)
    (g : ∀ i ∈ L, 4*D+t < driven x i o x.count) :
    (Bands.rows (rowBits n x.rows) L).card ≤ H := by
  by_cases two : TwoAxes L
  · exact pair_bound two b
  have valid : o < x.count := e.valid
  have pin : x.pin n (o+1) j = j := by
    have c : (x.cell j.val (o+1)).1 = j.val := by rw [Refill.update e u]
    rw [File.pin,dite_eq_left (c.trans_lt j.isLt)]
    exact Fin.ext c
  have r (i) (a : i ∈ L) (d : mask i.val = true) : False := by
    have h := v.upper i d
    rw [← driven_start] at h
    have y := telescope x i (Nat.zero_le o) valid.le
    have z := g i a
    omega
  have z := g j u
  rw [driven_end valid (show Selected x n o j from (e.area j).mpr u)] at z
  have q := row_bill (w o valid j L u pin e.area r two z)
  rw [Restitch.paint_eq] at q
  exact Nat.le_of_succ_le q

/-! Subtract the actual length of every outer edge on the path to a visible leaf. -/
def BudgetAt (x : Refill.File F) (C T k : ℕ) (L : Set (Fin n)) :=
  ∀ i ∈ L, C ≤ driven x i k x.count + T

theorem BudgetAt.split (w : BudgetAt x R T (o+(d+h)) (L ∪ J))
    (q : Disjoint L J) (s : (tag x n).Span (o+d) (o+d+h) J) :
    BudgetAt x R T (o+d) L ∧ BudgetAt x R T (o+d+h) J := by
  rw [← Nat.add_assoc] at w
  refine ⟨?_,fun i y => w i (.inr y)⟩
  intro i y
  have a := w i (.inl y)
  unfold driven File.pile at a
  rw [Refill.after s (Nat.le_add_right _ _) (Set.disjoint_left.mp q y)] at a
  exact a

end Sight
end Bound

end NR53.Branched.Rescan.Period
