import NR15.Tier.XjGet
import NR15.Tier.XkProgram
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

open NR15.Vote
variable {Y Y' : Type} {u : Route F n Y} {u' : Route F n Y'}

variable {y' : Refill.File F} {root' : Fin n → Fin n} {F₀ : Form F (Fin n → F)}
local notation "S₁" => Old.route root' y' F₀

theorem scripted (d : Read (orderTag n y.tape) 0 xs) :
    applyRows S z xs = program (R) S z xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [Read,Nat.zero_add] at d
    obtain ⟨h,r,_,l⟩ := registered (root:=root) (H₀:=H₀) d.1
    rw [applyRows,List.length_cons,program,tagAt,h,r,l,ih d.2,oneMore_eq,shear_eq]
    rfl

theorem play (v : Stack n y.tape xs) (q : RunsTo (R) γ y.count) (w : i ∈ L)
    (a : Reading (R) S L y.count k) :
    applyRows S z xs i = (R).basis k z i := by
  rw [scripted (root:=root) (H₀:=H₀) v.2,← v.1]
  exact a.out q rfl a.bound le_rfl w

theorem same_program (q : RunsTo (R) γ y.count) (d : RunsTo (S₁) γ y'.count)
    (w : ∀ x ∈ S, ¬Tiny x.1) (f : Peel.Trace n y.tape y'.tape)
    (v : i ∈ L) (a : Reading (R) S L y.count k) (b : Reading (S₁) S L y'.count l) :
    (R).basis k z i = (S₁).basis l z i := by
  obtain ⟨xs,e,t⟩ := f
  have s := read_sound e.2 (show RunsTo (R) γ xs.length by rw [← e.1];exact q)
  rw [← play e q v a,← play t d v b,apply_broad w,apply_fold s]

structure Echo (u : Route F n Y) (m : ℕ) (v : Route F n Y') (l : ℕ)
    (i : Fin n) : Prop where
  height : u.tall m i = v.tall l i
  same : ∀ k < m, ∀ h, Age u i k h →
    ∃ t < l, Age v i t h ∧ tagAt u k = tagAt v t

theorem outlined (q : RunsTo (R) γ y.count) (f : Peel.Trace n y.tape y'.tape)
    (x : ThickAt y.tape i) : Echo (R) y.count (S₁) y'.count i := by
  obtain ⟨xs,e,t⟩ := f
  have a := pulse_equiv e q x
  have h : (R).tall y.count i = (S₁).tall y'.count i := by
    change (R).tall y.tape.1 i = (S₁).tall y'.tape.1 i
    rw [e.1,t.1,← pulse_length e.2,← pulse_length t.2]
    · rw [a]
  refine ⟨h,?_⟩
  intro k b u d
  obtain ⟨j,z,p⟩ := Age.exists d.nonneg ((d.end_height b).trans_eq h)
  have w := pulse_get e.2 (b.trans_eq e.1) d
  have m := pulse_get t.2 (z.trans_eq t.1) p
  rw [a,w] at m
  exact ⟨_,z,p,Option.some.inj m⟩

end NR15.Coat
