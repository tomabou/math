import NR15.Tier.SrPost

/-! Lift the numerical solver on the actual changed components to a
single paid call. The local fee only enters the sum on the branch on
which the solver runs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {solver : Sparse.Input F → Sparse.Stage F}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {u : Cursor F} {fees : Data F → ℕ → ℝ}
  {domain : Data F → Prop}

namespace Cursor

def Fired (u : Cursor F) := u.Active ∧ u.cold ≠ true

theorem Fired.mem (h : u.Fired) : u.2 ∈ u.1.active :=
  Data.active_mem.mpr ⟨h.1.2,h.2⟩

abbrev charge (fees : Data F → ℕ → ℝ) (u : Cursor F) := u.bill (fees u.1)

theorem base_le (a : ∀ D j, 0 ≤ fees D j) (u : Cursor F) :
    u.base ≤ charge fees u :=
  Data.slot_le (a u.1) _

theorem charged (a : ∀ D j, 0 ≤ fees D j) (u : Cursor F) :
    1 ≤ charge fees u :=
  u.base_pos.trans (base_le a u)

end Cursor

def ComponentPaced (solver : Sparse.Input F → Sparse.Stage F)
    (domain : Data F → Prop) (fees : Data F → ℕ → ℝ) :=
  ∀ {ι : Type} (a : ι → Cursor F), (∀ i, domain (a i).1) → (∀ i, (a i).Fired) →
    Paced F a (fun i => (a i).stage solver) (fun i => Cursor.charge fees (a i))
      (fun i => (a i).depth)

section
variable {A : Type} {a : A → Cursor F} (iss : Issuer F) (g : HotSolves solver)
  (w : ∀ D j, 0 ≤ fees D j) (s : ComponentPaced solver domain fees)

include iss g w s

theorem hot_paced_act (h : ∀ i, domain (a i).1) (b : ∀ i, (a i).Active) :
    Paced F a (fun i => hot_act solver (a i).1 (a i).2 (a i).span (a i).mark (a i).ids)
      (fun i => Cursor.charge fees (a i)) (fun i => (a i).depth) := by
  let Q := fun i => (a i).depth
  have p := ((Cursor.paid_cool a).mono (fun i => Cursor.base_le w (a i))).paced Q
  refine Paced.choose (b:=fun i => (a i).skip)
    (d:=fun i => emit (a i).width (a i).mark (a i).ids ((a i).stage solver))
    (fun i => Cursor.charged w (a i)) p ?_ ?_
  · exact (Cursor.base_skip (a₀:=fun i : {i // (a i).cold = true} => a i.val) (fun i => b i.val)).mono
      (fun i => Cursor.base_le w (a i.val))
  exact Cursor.base_emit (a₀:=fun i : {i // (a i).cold = false} => a i.val) iss g (fun i => b i.val) (fun i => Cursor.base_le w (a i.val))
    (s _ (fun i => h i.val)
      (fun i => ⟨b i.val,fun v => Bool.false_ne_true (i.property.symm.trans v)⟩))

theorem hot_paced_item (h : ∀ i, domain (a i).1) (b : ∀ i, Ready (a i).1)
    (t : ∀ i, (a i).2 < (a i).1.size) :
    Paced F a (fun i => hot_item solver (a i).1 (a i).2)
      (fun i => Cursor.charge fees (a i)) (fun i => (a i).depth) := by
  let Q := fun i => (a i).depth
  have e := fun i => Cursor.charged w (a i)
  refine Paced.choose (b:=fun i =>
    hot_act solver (a i).1 (a i).2 (a i).span (a i).mark (a i).ids)
    (d:=fun i => Splice.empty F (a i).width) e ((fixed_accept.paid a e).paced Q) ?_ ?_
  · exact hot_paced_act iss g w s (fun i => h i.val)
      (fun i => ⟨b i.val,Data.live.mpr ⟨t i.val,i.property⟩⟩)
  exact ((Cursor.base_empty (fun i : {i // (a i).accepted = false} => a i.val)).mono (fun i => Cursor.base_le w (a i.val))).paced _

theorem hot_paced {a : A → Data F} (h : ∀ i, domain (a i)) (z : ∀ i, Ready (a i)) :
    Paced F a (fun i => hot_output solver (a i))
      (fun i => (a i).tariff (fees (a i))) (fun i => (a i).depth) := by
  let T := fun i => (a i).tariff (fees (a i))
  let Q := fun i => (a i).depth
  let l := fun i => (a i).size
  have b : Budget T := fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
    (Data.fee_room (w (a i)))
  have p := Paced.input (F:=F) (a:=a) (T:=T) (Q:=Q)
  have width := (fixed_width Fixed.var).paid a b
  exact Splice.paced (U:=fun i => (a i).installment (fees (a i))) (l:=l)
    (r:=fun i => hot_item solver (a i))
    b (fun i => (le_add_of_nonneg_right zero_le_one).trans (Data.fee_room (w (a i))))
    (fun i => Data.amortized (z i) _)
    (fun i j u => (Data.slot_fee (z i) u iss g).trans (Data.slot_le (w (a i)) j))
    ((width.paced Q).pair p.snd.snd.fst) p.fst.fst.snd.fst.fst
    (hot_paced_item (a:=fun j : Tick l => (a j.1,j.2.val)) iss g w s
      (fun j => h j.1) (fun j => z j.1) (fun j => j.2.isLt))

end
end NR53.Repair.Actual.Forest.Review
