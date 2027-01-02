import NR15.Scan.Walk

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scan

open NR53 NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {ι X Y : Type*}
  {T : ι → ℝ} {i j k l n m h b p q : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {u v : Mem ℕ} {r : Mem Bool} {s : Ids}
variable {σ : Mem ℕ} {b₀ : Info} {a₀ : ℕ × ℕ × F}

def repr (x : Front.Data F) (σ : Mem ℕ) (i : ℕ) := if i < x.1.1 then σ i else i

def keep (x : Front.Data F) (σ : Mem ℕ) (i : ℕ) := decide (repr x σ i = i)

structure Fit (x : Front.Data F) (h : ℕ) (σ : Mem ℕ) : Prop where
  width : x.1.2 ≤ x.1.1
  stable : ∀ i, repr x σ (repr x σ i) = repr x σ i
  less : ∀ i, repr x σ i < x.1.1 ↔ i < x.1.1
  black : ∀ i, repr x σ i < x.1.2 ↔ i < x.1.2
  group : ∀ i, x.2.1 (repr x σ i) = x.2.1 i
  alone : ∀ j < x.1.1, ∀ i, repr x σ i = x.2.1 j ↔ i = x.2.1 j
  skip : ∀ i, keep x σ i = false → x.2.1 i = h

def flat (x : Front.Data F) (σ : Mem ℕ) (a : Desk F) :=
  (∀ i, a.2.1 (repr x σ i) = a.2.1 i) ∧ (∀ i, a.2.2 (repr x σ i) = a.2.2 i)

def down (x : Front.Data F) (σ : Mem ℕ) (a : Desk F) : Desk F :=
  (a.1,fun i => if keep x σ i then a.2.1 i else 0,
    fun i => if keep x σ i then a.2.2 i else zeroCard 0)

def up (x : Front.Data F) (σ : Mem ℕ) (a : Desk F) : Desk F :=
  (a.1,fun i => a.2.1 (repr x σ i),fun i => a.2.2 (repr x σ i))

theorem up_down (g : Fit x h σ) (p : flat x σ a) : up x σ (down x σ a) = a := by
  have t (i) : keep x σ (repr x σ i) = true := decide_eq_true (g.stable i)
  simp only [up,down,t,ite_true,p.1,p.2]

theorem Fit.within (g : Fit z.1.1 h σ) (i : ℕ) :
    repr z.1.1 σ i < size z ↔ i < size z := by
  unfold size Front.width
  split
  · exact g.less i
  exact g.black i

theorem Fit.lookup (g : Fit x h σ) (a : Desk F) (i : ℕ) :
    Front.lookup x a (repr x σ i) = Front.lookup x a i := by
  simp only [Front.lookup,g.group]

theorem Fit.changed (_g : Fit x h σ) (i : ℕ) (u : keep x σ i = false) :
    i < x.1.1 := by
  by_contra f
  simp [keep,repr,f] at u


end NR15.Scan
