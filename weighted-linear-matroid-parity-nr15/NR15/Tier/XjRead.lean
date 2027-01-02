import NR15.Tier.XjWord
import NR15.Tier.XcAge
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Coat
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical Packing
open Phys.Bands Wedge.Spin.Fold Phys.Reader Branched Branched.Reduce
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m k l o d t : ℕ}
  {κ κ' : Replace.Packet F} {lit : Mem Bool} {γ : Fin n → Bool}
  {x : Postorder.Job F} {δ : Postorder.Split.Table}
  {ys xs : List (Slip F (Fin n))} {a b c : Slip F (Fin n)}
  {v w : Stamp n} {L : Set (Fin n)} {i j : Fin n}

variable {S : Set (Stamp n)} {z : Fin n → F}
  {a₀ : Slip F (Fin n)} {d₀ : ℤ}

open NR15.Radius
variable [NeZero n] {y : Refill.File F} {root : Fin n → Fin n}
  {H₀ : Form F (Fin n → F)}
local notation "R" => Old.route root y H₀


theorem registered (h : Has (orderTag n y.tape) k a) :
    (R).zone k = a.domain ∧ (R).top k = a.center ∧
      (R).dur k = a.width.toNat ∧ (R).col k = Wedge.offset a.center a.values := by
  have p : (y.tape.2.1.2 k).1 = a.center.val := h.pin
  have t : Old.pin n y.tape k = a.center := by simp [Old.pin,p]
  exact ⟨Set.ext h.area,t,congrArg Int.toNat h.time,by
    change Wedge.offset (Old.pin n y.tape k) ((orderTag n y.tape).col k) = _
    rw [t,h.row]⟩

theorem registered_up (h : Has (orderTag n y.tape) k a) (p : Row (R) γ k) : Upright a := by
  obtain ⟨_,t,e,d⟩ := registered (root:=root) (H₀:=H₀) h
  have b := p.positive
  rw [e] at b
  have u := p.off
  rw [d,t] at u
  exact ⟨by omega, by simpa [Wedge.offset,axis,sub_eq_zero] using u⟩

theorem read_sound (d : Read (orderTag n y.tape) 0 xs)
    (p : RunsTo (R) γ xs.length) : Sound xs := by
  induction xs with
  | nil => simp [Sound]
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at d
    intro v h
    rcases List.mem_cons.mp h with rfl|e
    · exact registered_up d.1 (p _ (Nat.lt_succ_self _))
    exact ih d.2 (fun _ e => p _ (Nat.lt_succ_of_lt e)) v e

def ThickAt (κ : Replace.Packet F) (i : Fin n) :=
  ∀ k < κ.1, i ∈ Old.area n κ k → ¬Tiny (Old.area n κ k)

theorem thick_read (h : ThickAt y.tape i) (d : Read (orderTag n y.tape) 0 xs)
    (t : a ∈ xs) (e : i ∈ a.domain) : ¬Tiny a.domain := by
  induction xs with
  | nil => simp at t
  | cons c xs ih =>
    rw [Read,Nat.zero_add] at d
    rcases List.mem_cons.mp t with rfl|g
    · have p : Old.area n y.tape xs.length = a.domain := Set.ext d.1.area
      rw [← p] at e ⊢
      exact h _ d.1.valid e
    exact ih d.2 g

theorem pulse_equiv (v : Stack n y.tape xs) (p : RunsTo (R) γ y.count)
    (h : ThickAt y.tape i) : pulses i (broad (Fold.fold xs)) = pulses i xs := by
  have t := read_sound v.2 (show RunsTo (R) γ xs.length by rw [← v.1];exact p)
  rw [pulse_broad _,pulse_fold t]
  intro a m e
  have r := (Collect.Balance.subfold xs).subset (List.mem_map.mpr ⟨a,m,rfl⟩)
  obtain ⟨c,k,d⟩ := List.mem_map.mp r
  have b : c.domain = a.domain := congrArg Prod.fst d
  rw [← b] at e ⊢
  exact thick_read h v.2 k e

end NR15.Coat
