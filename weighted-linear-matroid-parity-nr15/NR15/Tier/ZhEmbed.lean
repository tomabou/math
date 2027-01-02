import NR15.Tier.ZgSize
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


open NR15.Filtered NR53.Repair.Actual.Sparse
variable {a : ℕ} {sel : Mem Bool} {f : ℕ → Prop} {u : Route F n (Fin n)} {masks : Masks}

open NR15.Log


def choose (x : Refill.File F) (masks : Masks) (r : ℕ) (k : ℕ) :=
  looseMask masks k && decide (Fast.peak x k < r)

def selectors (x : Refill.File F) (masks : Masks) (r : ℕ) :=
  tab false x.count (choose x masks r)

def restricted (u v : Route F n (Fin n)) (ws : Fast.Ranges)
    (μ : Fin n → Prop) (δ : ℤ) (r k : ℕ) :=
  looseRow u v (checkpoints ws.1) μ δ k ∧ (v.top k).val < r

def collect (x : Refill.File F) (vs : Fast.Ranges) (masks : Masks) (r : ℕ) :=
  compact x vs (selectors x masks r) r

theorem Correct.chosen (v : Correct u (R) ws μ δ x.count masks)
    (h : Sparse.Listed n a x vs) (d : o < x.count) :
    selectors x masks r o = true ↔ restricted u (R) ws μ δ r o := by
  rw [selectors,tab_in _ _ d,choose,Bool.and_eq_true,decide_eq_true_iff,v.loose d,h.pivot _ d]
  rfl

theorem chosen_side (h : Sparse.Listed n a x vs) (p : k < vs.1.1)
    (w : r = n ∨ r = a)
    (e : sliceCol n x vs (selectors x masks r) k i ≠ 0) :
    i.val < r := by
  rcases w with rfl|rfl
  · exact i.isLt
  obtain ⟨_,y,b,d,_⟩ := event h p e
  rw [selectors,tab_in _ _ (y.trans_le (h.good.partition.upper p))] at b
  have s := (Bool.and_eq_true _ _).mp b
  have t := h.support _ (y.trans_le (h.good.partition.upper p)) _ d
  have g := h.pivot _ (y.trans_le (h.good.partition.upper p))
  rw [g] at s
  exact of_decide_eq_true (t.trans s.2)

theorem Correct.sparse (v : Correct u (R) ws μ δ x.count masks)
    (h : Sparse.Listed n a x vs) (d : r ≤ n) (w : r = n ∨ r = a)
    (g : ∀ i, ((Radius.loose u (R) x.count (checkpoints ws.1) μ δ i).card:ℤ) ≤ 8*δ+10) :
    let z := collect x vs masks r
    Valid n z ∧ product n z = chain (shearAt (R)) (restricted u (R) ws μ δ r) x.count ∧
      z.1 ≤ r * (8*δ+10).toNat := by
  have e := fun k a => v.chosen (r:=r) h (o:=k) a
  obtain ⟨b,c⟩ := written (root:=root) (H:=H) h d
    (fun _ t _ => chosen_side h t w) e
  exact ⟨b,c,compact_size h d (fun _ h y => ((e _ h).mp y).1) g⟩

theorem Correct.whole (v : Correct u (R) ws μ δ x.count masks)
    (h : Sparse.Listed n a x vs)
    (g : ∀ i, ((Radius.loose u (R) x.count (checkpoints ws.1) μ δ i).card:ℤ) ≤ 8*δ+10) :
    let z := collect x vs masks n
    Valid n z ∧ product n z = looseMatrix u (R) x.count (checkpoints ws.1) μ δ ∧
      z.1 ≤ n * (8*δ+10).toNat := by
  obtain ⟨b,c,e⟩ := v.sparse h le_rfl (.inl rfl) g
  exact ⟨b,c.trans (Filtered.same fun _ _ =>
    ⟨fun w => w.1,fun z => ⟨z,Fin.isLt _⟩⟩),e⟩

end NR15.Ruler
