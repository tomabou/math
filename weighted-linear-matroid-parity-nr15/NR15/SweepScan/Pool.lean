import NR15.SweepScan.Reader

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {seed : Desk F} {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

structure Pool (F : Type) [Field F] [DecidableEq F] where
  seed : Desk F
  x : Front.Data F
  h : ℕ
  σ : Mem ℕ
  a : Desk F
  c : Window
  valid : Ok seed x h σ a c

namespace Pool
variable (s : Pool F)
def input := box s.x s.h s.σ s.a s.c
def output := box s.x s.h s.σ (sequence s.seed s.x (count s.x)) (endAt s.x)
def test := decide (s.c.1 < passes s.x)
def cost := total s.x s.h s.σ s.a s.c
def charge :=
  if here s.c < s.x.1.1 then jobCost s.x s.h s.σ s.a s.c else 1
def small := box s.x s.h s.σ (spent s.x s.c.1 (here s.c) s.a) (land s.x s.σ s.a s.c)
def next := if here s.c < s.x.1.1 then s.small else roundEnd s.input

theorem awake (v : s.test = true) : At s.seed s.x s.h s.σ s.a s.c := by
  rcases s with ⟨seed,x,h,σ,a,c,u⟩
  simp only [test] at v
  cases u with
  | ready p => exact p
  | done => simp [endAt] at v

theorem sleep (v : s.test = false) : s.output = s.input := by
  rcases s with ⟨seed,x,h,σ,a,c,u⟩
  simp only [test] at v
  cases u with
  | ready p => simp [p.running] at v
  | done => rfl

theorem one : 1 ≤ s.charge := by
  rw [charge]
  split
  · exact Nat.le_add_right _ _
  exact le_rfl

theorem reaches (v : s.test = true) :
    ∃ t : Pool F, t.input = s.next ∧ s.output = t.output ∧ s.charge+t.cost ≤ s.cost := by
  have p := s.awake v
  by_cases q : here s.c < s.x.1.1
  · refine ⟨⟨_,_,_,_,_,_,.ready (p.advance q).1⟩,?_,rfl,?_⟩
    · rw [next,ite_eq_left q];rfl
    rw [charge,ite_eq_left q]
    exact p.progress q
  refine ⟨⟨_,_,_,_,_,_,p.wrap (p.limit.antisymm (not_lt.mp q))⟩,?_,rfl,?_⟩
  · rw [next,ite_eq_right q];rfl
  rw [charge,ite_eq_right q]
  exact p.complete

end Pool


end NR15.Rake
