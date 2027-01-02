import NR15.Tier.XjAction
import NR15.Tier.WvProject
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


def tagAt (u : Route F n Y) (k : ℕ) : Stamp n := (u.zone k,u.top k)

def oneMore (p : Fin n) (f z : Fin n → F) (i : Fin n) :=
  z i + if i = p then f ⬝ᵥ z else 0

theorem oneMore_eq (p : Fin n) (f z : Fin n → F) :
    oneMore p f z = Matrix.toLin' (changeAt p f)ᵀ z := by
  funext i
  symm
  rw [Matrix.toLin'_apply,changeAt,Matrix.transpose_add,Matrix.transpose_one,
    Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply,oneMore]
  congr 1
  change _ ⬝ᵥ _ = _
  by_cases t : i = p
  · rw [ite_eq_left t]
    apply congrArg (fun x => x ⬝ᵥ z)
    ext j
    simp [Matrix.transpose_apply,Matrix.vecMulVec_apply,t]
  rw [ite_eq_right t]
  exact Finset.sum_eq_zero fun j _ => by simp [Matrix.transpose_apply,Matrix.vecMulVec_apply,t]

def program (u : Route F n Y) (S : Set (Stamp n)) (z : Fin n → F) :
    ℕ → Fin n → F
  | 0 => z
  | k+1 => if tagAt u k ∈ S then oneMore (u.top k) (u.col k) (program u S z k)
    else program u S z k

structure Reading (u : Route F n Y) (S : Set (Stamp n)) (L : Set (Fin n)) (m k : ℕ) :
    Prop where
  bound : k ≤ m
  closed : Sealed u k L
  take : ∀ t < m, u.top t ∈ L → (tagAt u t ∈ S ↔ t < k)

theorem Reading.into (a : Reading u S L m k) (q : RunsTo u γ m)
    (p : u.basis 0 = LinearMap.id) (g : o ≤ k) :
    ∀ i ∈ L, program u S z o i = u.basis o z i := by
  induction o with
  | zero => rw [p];exact fun _ _ => rfl
  | succ o ih =>
    have t := g.trans a.bound
    have b := q o t
    have h := ih (Nat.le_of_succ_le g)
    intro i w
    rw [program,basis_next b]
    by_cases f : i = u.top o
    · subst i
      rw [ite_eq_left ((a.take o t w).mpr g),oneMore]
      simp only [ite_true,h _ w]
      congr 1
      apply sum_congr rfl
      intro j _
      by_cases c : u.col o j = 0
      · rw [c,zero_mul,zero_mul]
      have r : RunsTo u γ k := fun _ e => q _ (e.trans_le a.bound)
      rw [h j ((a.closed.layer r g b.held (b.support j c).1).mp w)]
    rw [ite_eq_right f,add_zero]
    split <;> simp only [oneMore,ite_eq_right f,add_zero,h _ w]

theorem Reading.out (a : Reading u S L m k) (q : RunsTo u γ m)
    (p : u.basis 0 = LinearMap.id) (g : k ≤ o) (d : o ≤ m) (w : i ∈ L) :
    program u S z o i = u.basis k z i := by
  induction o with
  | zero =>
    have e := Nat.eq_zero_of_le_zero g
    subst k
    exact a.into q p le_rfl i w
  | succ o ih =>
    rcases eq_or_lt_of_le g with rfl|b
    · exact a.into q p le_rfl i w
    have t := ih (Nat.le_of_lt_succ b) (Nat.le_of_succ_le d)
    rw [program]
    split
    next x =>
      have z₁ : i ≠ u.top o := fun h =>
        (Nat.not_lt.mpr (Nat.le_of_lt_succ b)) ((a.take _ d (h ▸ w)).mp x)
      rw [oneMore,ite_eq_right z₁,add_zero,t]
    exact t

end NR15.Coat
