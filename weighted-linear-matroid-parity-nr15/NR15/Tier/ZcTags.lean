import NR15.Tier.ZcPick
import NR15.Tier.ZbReady
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ruler
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill
open Postorder.Split Contacts.Remap
open NR15.Radius
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k o t m b l r : ℕ}
  {x y : Refill.File F} {vs ws : Fast.Ranges} {marks : Mem Bool} {μ : Fin n → Prop}
  {i j : Fin n} {δ : ℤ} {v : Fast.Totals} {earliest : Mem ℕ}
  {root : Fin n → Fin n} {H H' : Form F (Fin n → F)} {color : Fin n → Bool}
  {ι : Type*} {T : ι → ℝ}
variable [NeZero n]
local notation "R" => Old.route root x H
local notation "S" => Old.route root y H'
local notation "dv" => Prod.fst vs
local notation "ks" => cut dv k
local notation "ke" => cut dv (k+1)



abbrev Masks := Mem (Bool × Bool)

def masks (y : Refill.File F) (ws : Fast.Ranges) (δ : ℤ) (caps : Mem ℕ)
    (v : Fast.Totals) (earliest : Mem ℕ) : Masks :=
  tab (false,false) y.count fun o =>
    let i := Fast.peak y o
    let t := pick ws v earliest o i ws.1.1
    (t.2,decide ((t.1:ℤ)+δ < (caps i:ℤ)))

def classify (y : Refill.File F) (ws : Fast.Ranges) (δ : ℤ)
    (caps : Mem ℕ) (marks : Mem Bool) :=
  masks y ws δ caps (Fast.totals y) (entries y.width ws marks)

def classifyBoth (x y : Refill.File F) (vs ws : Fast.Ranges) (marks : Mem Bool) (δ : ℤ) :=
  (classify x vs δ (caps x vs marks) marks,classify y ws δ (caps x vs marks) marks)

structure Correct (u : Route F n (Fin n)) (v : Route F n (Fin n)) (vs : Fast.Ranges)
    (μ : Fin n → Prop) (δ : ℤ) (m : ℕ) (masks : Masks) : Prop where
  charge : ∀ k < m, (masks k).1 = true ↔ activeMark v μ k
  hold : ∀ k < m, (masks k).2 = true ↔ Held u v (checkpoints vs.1) μ δ k

theorem classified {a : ℕ} (h : Sparse.Listed n a x vs) (d : Sparse.Listed n a y ws)
    (z : ∀ i : Fin n, marks i.val = true ↔ μ i) (u : 0 ≤ δ)
    (q : RunsTo (R) color x.count) (r : RunsTo (S) color y.count)
    (b : ∀ o < y.count, Held (R) (S) (checkpoints dv) μ δ o →
      ∀ i ∈ (S).zone o, TestAt (R) (S) (checkpoints dv) μ δ o i) :
    Correct (R) (S) vs μ δ y.count (classify y ws δ (caps x vs marks) marks) := by
  have t (k) (f : k < y.count) := picked (root:=root) (H:=H') d.good d.width z f ((S).top k)
  have g (k) (f : k < y.count) : Fast.peak y k = ((S).top k).val := d.pivot k f
  constructor
  · intro k f
    rw [classify,masks,tab_in _ _ f,d.width,g _ f]
    exact (t k f).2
  intro k f
  rw [classify,masks,tab_in _ _ f,d.width,g _ f]
  dsimp only
  rw [decide_eq_true_iff,(t k f).1,← test_iff h.good h.width z q u]
  exact ⟨fun e => ⟨_,(r _ f).held,e⟩,fun e => b _ f e _ (r _ f).held⟩

theorem both {a : ℕ} {G : Matrix (Fin n) (Fin n) F}
    (h : Sparse.Listed n a x vs) (d : Sparse.Listed n a y ws)
    (z : ∀ i : Fin n, marks i.val = true ↔ μ i)
    (b : Boundaries (R) (S) color x.count y.count G (checkpoints dv) μ δ) :
    let c := classifyBoth x y vs ws marks δ
    Correct (R) (R) vs μ δ x.count c.1 ∧ Correct (R) (S) vs μ δ y.count c.2 :=
  ⟨classified h h z b.nonneg b.old b.old b.before,classified h d z b.nonneg b.old b.new b.after⟩

end NR15.Ruler
