import NR15.Pursuit.Begin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pursuit

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}

def Keeps (d : ℕ) (book book' : Mem Bank.Page) := ∀ r < d, book' r = book r

structure Ride (x : Source F n) (S : Set (Fin n)) (m f : Mem Bool)
    (a : Bank.Old F n) (i : Fin n) (y : Panel F) (d : ℕ) (book : Mem Bank.Page)
    (a₀ : Bank.Old F n) (y₀ : Panel F) (book' : Mem Bank.Page) (E : Set (Fin n))
    (k t b : ℕ) : Prop where
  plan : Train x S book' d a a₀ i E k t
  screen : Screen x.color a₀ y₀
  cost : debit x a + b ≤ debit x a₀
  saved : Keeps d book book'
  run : Walk action (issue x S m f y d book (i.val+1))
    (issue x S m f y₀ (d+k) book' 0) b k

theorem keeps (book : Mem Bank.Page) (d : ℕ) (y : Panel F) (i : Fin n) :
    Keeps d book (extend book d y i) :=
  fun _ e => ite_eq_right e.ne

theorem record {d : ℕ} (h : Keeps (d+1) (extend book d y i) book') :
    book' d = page y.1 i.val := by rw [h d (Nat.lt_succ_self d)]; exact ite_eq_left rfl

theorem earlier {d : ℕ} (h : Keeps (d+1) (extend book d y i) book') :
    Keeps d book book' := fun r v => (h r (by omega)).trans (keeps book d y i r v)

namespace Ready
variable (z : Ready x S m f y a) (l₀ : Lead x a S i)
  (q : Meter.Step x a a₁ (page y.1 i.val) i)
include z l₀ q

theorem one (e : Screen x.color a₁ (stage y i.val x.cap))
    (u : pick x S m f (stage y i.val x.cap) = 0) (w : Done x a₁ S)
    (d : ℕ) (book : Mem Bank.Page) :
    Ride x S m f a i y d book a₁ (stage y i.val x.cap) (extend book d y i)
      (cell a i) 1 (a.pile (a.owner i)).1 (Meter.fee x.cap (cell a i)) := by
  refine ⟨.one z.fits l₀ ?_ w,e,q.charged,keeps book d y i,Walk.one ?_⟩
  · rw [show extend book d y i d = page y.1 i.val from ite_eq_left rfl]
    exact q
  have r := z.run q d book
  dsimp only at r
  rw [u] at r
  exact r

theorem cons (u : pick x S m f (stage y i.val x.cap) = j.val+1)
    (v : Ride x S m f a₁ j (stage y i.val x.cap) (d+1) (extend book d y i)
      a₀ y₀ book' E k t b) :
    Ride x S m f a i y d book a₀ y₀ book' E (k+1) (t+(a.pile (a.owner i)).1)
      (Meter.fee x.cap (cell a i) + b) := by
  refine ⟨.more z.fits l₀ ?_ v.plan,v.screen,?_,earlier v.saved,?_⟩
  · rw [record v.saved]; exact q
  · rw [← Nat.add_assoc]
    exact (Nat.add_le_add_right q.charged b).trans v.cost
  have r := z.run q d book
  dsimp only at r
  rw [u] at r
  rw [show d+(k+1)=d+1+k by omega,Nat.cast_add]
  exact .cons r v.run
end Ready

end NR15.Pursuit
