import NR15.Pursuit.Ride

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

theorem Ready.ride (z : Ready x S m f y a) (l₀ : Lead x a S i)
    (d : ℕ) (book : Mem Bank.Page) :
    ∃ a₀ y₀ book' E k t b, Ride x S m f a i y d book a₀ y₀ book' E k t b := by
  generalize h : x.cap - a.slots i = u
  induction u using Nat.strong_induction_on generalizing y a i d book with
  | h u ih =>
    obtain ⟨a₁,q,z'⟩ := z.start l₀
    rcases z'.test with ⟨p,v⟩|⟨j,p,g⟩
    · exact ⟨_,_,_,_,_,_,_,z.one l₀ q z'.shown p v d book⟩
    have e : j ∈ cell a i := by
      have r : Meter.Step x a a₁ ((fun _ => page y.1 i.val) 0) i := q
      exact close (book:=fun _ => page y.1 i.val) (i₀:=0) z.fits l₀ r g
        (show j ∈ cell a₁ j from rfl)
    have h' : x.cap-a₁.slots j < u := by
      rw [q.slots,ite_eq_left e]
      have := z.correct.space l₀.toHot
      omega
    obtain ⟨_,_,_,_,_,_,_,v⟩ := ih _ h' z' g (d+1) (extend book d y i) rfl
    exact ⟨_,_,_,_,_,_,_,z.cons l₀ q p v⟩

def series : Row (Job F) (Job F) := fun u v t =>
  Stopped action more (u,u.1.2) v t

theorem series_bill : Bill F (series (F:=F)) := by
  have z := (pay_action (F:=F)).stop (test:=more)
    (by unfold more; circuit)
    (fun {x y t} r => ⟨r.1,le_trans
      (show (1:ℝ) ≤ Slope.cost (data x) by
        exact_mod_cast (show 1 ≤ Slope.cost (data x) by unfold Slope.cost;omega)) r.2.2⟩)
  apply Bill.uniform
  intro I a b T e
  have h : Budget T := by
    intro i
    obtain ⟨_,u,w,_,_,r⟩ := e i
    have g := w.sum (fun {x y t} r => le_trans
      (show (1:ℝ) ≤ Slope.cost (data x) by
        exact_mod_cast (show 1 ≤ Slope.cost (data x) by unfold Slope.cost;omega)) r.2.2)
    exact le_trans (le_add_of_nonneg_left ((Nat.cast_nonneg _).trans g)) r
  exact (Paid.input.pair Paid.input.fst.snd).seq (z.paid (fun i => e i))

theorem Ride.series (v : Ride x S m f a i y d book a₀ y₀ book' E k t b) :
    Pursuit.series (issue x S m f y d book (i.val+1))
      (issue x S m f y₀ (d+k) book' 0) ((b:ℝ)+1) :=
  ⟨_,_,v.run,v.plan.path.time.trans ((Nat.le_add_left _ _).trans v.plan.fit),rfl,le_rfl⟩

end NR15.Pursuit
