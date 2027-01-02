import NR15.Tier.XjRead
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


theorem pulse_length (d : Read (orderTag n y.tape) 0 xs) :
    ((pulses i xs).length:ℤ) = (R).tall xs.length i := by
  induction xs with
  | nil => simp [pulses,Route.tall]
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at d
    obtain ⟨e,_,t,_⟩ := registered (root:=root) (H₀:=H₀) d.1
    rw [pulses,List.length_append,List.length_cons,Nat.cast_add,ih d.2,
      Route.tall_next,e,t]
    split <;> simp

theorem pulse_get (d : Read (orderTag n y.tape) 0 xs) (g : k < xs.length)
    (u : Age (R) i k d₀) :
    (pulses i xs)[d₀.toNat]? = some ((R).zone k,(R).top k) := by
  induction xs with
  | nil => simp at g
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at d
    rw [pulses]
    have w := pulse_length (i:=i) (root:=root) (H₀:=H₀) d.2
    have p := u.nonneg
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ g) with rfl|t
    · obtain ⟨h,r,l,_⟩ := registered (root:=root) (H₀:=H₀) d.1
      have f := u.start
      have z := u.stop
      rw [Route.tall_next,ite_eq_left u.live,l] at z
      have y : i ∈ a.domain := h ▸ u.live
      rw [List.getElem?_append_right (by omega),ite_eq_left y,h,r]
      rw [List.getElem?_eq_getElem (by rw [List.length_replicate];omega),List.getElem_replicate]
      rfl
    have h := u.end_height t
    rw [List.getElem?_append_left (by omega)]
    exact ih d.2 t

end NR15.Coat
