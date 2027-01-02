import NR15.Cedar.Order
import NR15.Cedar.Blank
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Roll NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched NR53.Branched.Refill NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Refill.File F} {a : Fin n → Fin n} {p : Fin n → ℤ}
  {S : Set (Fin n)} {h : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}
variable {a₀ a₁ : Entry F} {q q' : List (Entry F)}
open NR15.Vote


def EqualRow (n : ℕ) (f g : Replace.Packet F) (k : ℕ) :=
  Old.area n f k = Old.area n g k ∧
    (∀ i ∈ Old.area n f k, item f k i.val = item g k i.val)

theorem Agree.peel (h : Marked n f (t+1)) (u : Marked n g (s+1))
    (w : Agree n f g (t+1) (s+1)) :
    Agree n f g t s ∧ (∀ i ∈ Old.area n f t, item f t i.val = item g s i.val) := by
  have z := last h u w
  have a (i : Fin n) (e : i ∈ Old.area n f t) :
      item f t i.val = item g s i.val ∧ code f i.val t = code g i.val s := by
    have p := w i
    rw [at_head e,at_head (z ▸ e : i ∈ Old.area n g s)] at p
    exact List.cons.inj p
  refine ⟨fun i => ?_,fun i e => (a i e).1⟩
  by_cases e : i ∈ Old.area n f t
  · exact (a i e).2
  exact (skipped e).symm.trans ((w i).trans (skipped (z ▸ e : i ∉ Old.area n g s)))

theorem Agree.zero (w : Agree n f g 0 s) (u : Marked n g s) : s = 0 := by
  cases s with
  | zero => rfl
  | succ s =>
    obtain ⟨i,q,_⟩ := u.named _ (Nat.lt_succ_self _)
    have m : [] = _ := (show [] = code g i.val (s+1) from w i).trans (at_head q)
    cases m

theorem Agree.len (h : Marked n f t) (u : Marked n g s) (w : Agree n f g t s) : t = s := by
  induction t generalizing s with
  | zero => exact (w.zero u).symm
  | succ t ih =>
    cases s with
    | zero => exact w.symm.zero h
    | succ s => exact congrArg Nat.succ (ih h.first u.first (peel h u w).1)

theorem Agree.same (h : Marked n f t) (u : Marked n g t) (w : Agree n f g t t) (a : k < t) :
    EqualRow n f g k := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases (Nat.le_of_lt_succ a).eq_or_lt with rfl|a
    · exact ⟨last h u w,(peel h u w).2⟩
    exact ih h.first u.first (peel h u w).1 a

theorem EqualRow.data (c : EqualRow n f g k) (w : ∃ i, i ∈ Old.area n f k) :
    (f.2.1.2 k).1 = (g.2.1.2 k).1 ∧
    (f.2.1.2 k).2.2.2.1.toNat = (g.2.1.2 k).2.2.2.1.toNat ∧
    ∀ i ∈ Old.area n f k, f.2.2 k i.val = g.2.2 k i.val := by
  obtain ⟨i,h⟩ := w
  have e := c.2 i h
  have p : (f.2.1.2 k).1 = (g.2.1.2 k).1 := congrArg (fun u : Entry F => u.1) e
  refine ⟨p,congrArg (fun a => a.2.1) e,?_⟩
  intro j m
  have d := congrArg (fun a => a.2.2) (c.2 j m)
  simp only [item,p,sub_left_inj] at d
  exact d


end NR15.Cedar
