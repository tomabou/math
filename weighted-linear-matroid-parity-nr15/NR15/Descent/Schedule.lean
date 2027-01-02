import NR15.Descent.Travel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Descent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {A : Mem Chain.Strip} {B : Mem Chain.Strip}


theorem Valid.travel (q : Valid x m y a) (d : ℕ) (A : Mem Chain.Strip) :
    ∃ y₀ B a₀ k t b, Travel x m y d A a y₀ B a₀ k t b := by
  generalize h : Train.rest x a = u
  induction u using Nat.strong_induction_on generalizing a y d A with
  | h u ih =>
    rcases q.chosen with ⟨e,g⟩|⟨i,e,g⟩
    · exact ⟨_,_,_,_,_,_,q.stop d A e g⟩
    obtain ⟨l,s,a₁,y₁,c,w,z,e₀,r⟩ := q.emit g
    have v : Train.rest x a₁ < u := by
      obtain ⟨_,_,_,j,_⟩ := w.data
      have := j.charge
      have := j.positive
      omega
    obtain ⟨_,_,_,_,_,_,p⟩ := ih _ v z (d+1) (store A d s) rfl
    exact ⟨_,_,_,_,_,_,q.next e w z e₀ r p⟩

def expense (x : Source F n) :=
  2*(x.hit.toFinset.card*x.cap)*Meter.unit n x.cap + x.cap*(n*x.cap) + n+1

theorem Travel.execute (u : Travel x m y d A a y₀ B a₀ k t b) (q : Valid x m y a) :
    loop (cursor x m y d A) (cursor x m y₀ (d+k) B) (expense x) := by
  have h : size (cursor x m y d A).1.1 = n := q.width
  refine ⟨by exact_mod_cast (show 1 ≤ expense x by unfold expense;omega),
    ?_,k,b,u.run,?_,u.off,?_⟩
  · rw [h];exact_mod_cast (show n ≤ expense x by unfold expense;omega)
  · rw [h];exact u.plan.steps
  exact_mod_cast (show b+1 ≤ expense x by
    have l := u.cost
    have j := Nat.mul_le_mul_right (Meter.unit n x.cap) (u.plan.spent.1.trans u.plan.limit)
    have r := Meter.bound u.result.state
    rw [Nat.mul_comm (Meter.unit n x.cap)] at r
    unfold expense
    rw [Nat.mul_assoc]
    omega)

def blank : Mem Chain.Strip := fun _ => Chain.strip ((0,0),0,0) 0 empty 0 0 0
abbrev Record (F : Type) := Panel F × ℕ × Mem Chain.Strip

def runs : Row (Ask F) (Record F) := fun u r b =>
  (size u:ℝ)+1 ≤ b ∧ ∃ z, loop (dispatch u 0 blank) z b ∧ r = (z.1.1.2,z.2)

theorem pay_runs : Bill F (runs (F:=F)) := by
  apply Bill.uniform
  intro I a b t w
  choose z u using fun i => (w i).2
  have h : Budget t := fun i => (u i).1.1
  have p : Fixed F (fun r : Ask F => (r,(0:ℕ),blank)) := by
    unfold blank Chain.strip empty
    circuit
  have s := ((p.paid a h).seq (pay_dispatch _ h (fun i => (w i).1))).seq
    (pay_loop.paid (fun i => (u i).1))
  exact (s.fst.fst.snd.pair s.snd).congr fun i => (u i).2.symm

theorem Valid.run (q : Valid x m y a) :
    ∃ y₀ B a₀ k t, Valid x m y₀ a₀ ∧ Route x B 0 a a₀ k t ∧
      runs (ask x m y) (y₀,k,B) (expense x) := by
  obtain ⟨_,_,_,_,_,_,w⟩ := q.travel 0 blank
  refine ⟨_,_,_,_,_,w.result,w.plan,?_,_,w.execute q,?_⟩
  · rw [q.width]
    exact_mod_cast (show n+1 ≤ expense x by unfold expense;omega)
  simp [cursor,dispatch,ask]


end NR15.Descent
