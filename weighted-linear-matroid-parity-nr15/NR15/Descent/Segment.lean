import NR15.Descent.Start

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
variable {v v' : Pursuit.Job F} {A : Mem Chain.Strip}

def placed (p : Mouth.Scale) (S : Set (Fin n)) := scale p (Mouth.mass p S)

def strip (x : Source F n) (a : Bank.Old F n) (i : Fin n) (book : Mem Bank.Page)
    (k : ℕ) :=
  Chain.strip (placed x.scale (cell a i)) x.cap book 0 k (a.slots i)

structure Segment (x : Source F n) (a a₀ : Bank.Old F n) (i : Fin n)
    (t : ℕ) (s : Chain.Strip) : Prop where
  data : ∃ book E k, Train x (cell a i) book 0 a a₀ i E k t ∧ s = strip x a i book k

theorem Valid.emit (q : Valid x m y a) (h : Hot x.scale x.hit a i) :
    ∃ t s a₀ y₀ c, Segment x a a₀ i t s ∧ Valid x m y₀ a₀ ∧ debit x a + c ≤ debit x a₀ ∧
      send (ask x m y,i.val+1) (y₀,s) ((c+Meter.unit n x.cap:ℕ):ℝ) := by
  obtain ⟨a₀,y₀,book,E,k,t,c,u⟩ := (q.ready h).ride (Valid.lead h) 0 empty
  let w := issue x (cell a i) m (page y.1 i.val).1 y₀ (0+k) book 0
  refine ⟨t,strip x a i book k,a₀,y₀,c,⟨book,E,k,u.plan,rfl⟩,
    ⟨u.plan.last.1,u.screen,q.marks⟩,u.cost,?_,w,?_,?_⟩
  · rw [q.width]
    exact_mod_cast (show n+1 ≤ c+Meter.unit n x.cap by unfold Meter.unit;omega)
  · rw [q.start h]
    obtain ⟨j,z,v,l,f,r⟩ := u.series
    refine ⟨j,z,v,l,f,r.trans ?_⟩
    exact_mod_cast (show c+1 ≤ c+Meter.unit n x.cap by unfold Meter.unit;omega)
  change (y₀,strip x a i book k) = (y₀,
    Chain.strip (placed x.scale (cell a i)) x.cap book 0 (0+k) (y.2.1 i.val))
  rw [Nat.zero_add,q.shown.count]
  rfl

end NR15.Descent
