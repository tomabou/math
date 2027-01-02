import NR15.Flag.GateResponse

/-! Consecutive changes of correction source measured through ordinary
field-valued tests. Zero-coefficient output columns can sit between
any two comparisons. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F I N C H E J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {u : I → Probe F (N → F)} {l : List I} {j : J} {e : E} {n : ℕ}
  {s : Setting o stem v u E J} {A : Wedge.Form F (N → F)}

def constants (I : Type) (x : E → F) : E → Base I F :=
  fun t => MvPolynomial.C (x t)

theorem proportional {S : Set E} {x y : E → F}
    (p : Circuit.Proportional S (constants I x) (constants I y)) :
    Circuit.Proportional S x y := by
  obtain ⟨t,h,a,b,k⟩ := p
  refine ⟨t,h,fun z => a (by simp [constants,z]),fun z => b (by simp [constants,z]),?_⟩
  intro f u
  apply MvPolynomial.C_injective (Key I) F
  rw [map_mul,map_mul]
  exact k f u

structure Shift (s : Setting o stem v u E J) (i j : J) (S T : Set E) where
  x : N → F
  y : N → F
  cx : F
  cy : F
  before : Set E
  reuse : T ⊆ S
  post : T ⊆ before
  old : ∀ e ∈ T, s.row e (s.column i) = cx * s.row e x
  new : ∀ e ∈ T, s.row e (s.column j) = cy * s.row e y
  lift : ∀ e ∈ before, ∃ f ∈ T, s.row e x = s.row f x ∧ s.row e y = s.row f y
  changes : ¬ Circuit.Proportional before (fun e => s.row e x) (fun e => s.row e y)

def Shift.certificate {i j : J} {S T : Set E} (w : s.Shift i j S T) (g : s.NeutralFree A) :
    Change (build g).circuit i j S T where
  x := constants I fun e => s.row e w.x
  y := constants I fun e => s.row e w.y
  u := MvPolynomial.C w.cx
  v := MvPolynomial.C w.cy
  before := w.before
  reuse := w.reuse
  post := w.post
  xvalue := fun t h => by rw [g.value,w.old _ h,map_mul];rfl
  yvalue := fun t h => by rw [g.value,w.new _ h,map_mul];rfl
  lift := by
    intro t h
    obtain ⟨f,u,x,y⟩ := w.lift _ h
    exact ⟨f,u,congrArg MvPolynomial.C x,congrArg MvPolynomial.C y⟩
  change := fun p => w.changes (proportional p)

structure Sequence (s : Setting o stem v u E J) (A : Wedge.Form F (N → F)) where
  n : ℕ
  arm : ℕ → J
  post : ℕ → Set E
  failed : ∀ i < n, ∀ e ∈ post i, ∀ a, s.responseAt A e (arm i) a = 0
  visible : ∀ i < n, ∃ e ∈ post i, s.row e (s.column (arm i)) ≠ 0
  shift : ∀ i, i+1 < n → s.Shift (arm i) (arm (i+1)) (post i) (post (i+1))

def Sequence.pack (x : s.Sequence A) (g : s.NeutralFree A) :
    Segments (build g).circuit where
  n := x.n
  arm := x.arm
  post := x.post
  good := fun i h => g.good (x.failed i h) (x.visible i h)
  change := fun i h => (x.shift i h).certificate g

end NR15.Flag.Pf.Tag.Setting

