import NR15.Flag.Beam
/-! A packet of physical rows at one boundary, and one phase
acting on it. The entry records only actual pivot coefficients. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Beam
open NR53 NR53.Wedge Module NR15.Run NR15.Flag.Ordered
open NR15.Flag.Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {s : Fin N → ℤ} {i j k : Fin N} {u v : ℤ} {T : Set (Fin N)}
    {A B : Fin N → F} {c : Bool}
    {uid : Fin N → ℕ} {row : Ids}
    {φ : Dual F (Fin N → F)}

structure Surface (F : Type) (N : ℕ) where
  dom : Set (Fin N)
  rate : Fin N → ℤ
  atRow : Fin N → Fin N → F

def Colored (s : Fin N → ℤ) (X : Surface F N) :=
  ∀ i ∈ X.dom, solid s (s i) (X.atRow i)

def Surface.Agrees (X Y : Surface F N) :=
  X.dom ⊆ Y.dom ∧ ∀ i ∈ X.dom, X.rate i = Y.rate i ∧ X.atRow i = Y.atRow i

structure Phase (uid : Fin N → ℕ) (X Y : Surface F N) (e : Sluice.Entry F)
    (j : Fin N) : Prop where
  dom : X.dom = Y.dom
  hub : j ∈ X.dom
  tip : e.2.1 = uid j
  diagonal : e.2.2.2 (uid j) = 0
  outside : ∀ i ∉ X.dom, e.2.2.2 (uid i) = 0
  fixed : ∀ i ∈ X.dom, i ≠ j → Y.rate i = X.rate i
  range : ∀ i ∈ X.dom, e.2.2.2 (uid i) ≠ 0 → e.1.1.1 ≤ X.rate i ∧ X.rate i ≤ e.1.1.2
  value : ∀ i ∈ X.dom, Y.atRow i = X.atRow i - e.2.2.2 (uid i) • X.atRow j

variable {X Y Z : Surface F N} {e : Sluice.Entry F}

theorem Surface.Agrees.refl (X : Surface F N) : X.Agrees X :=
  ⟨Set.Subset.refl _,fun _ _ => ⟨rfl,rfl⟩⟩

theorem Surface.Agrees.trans (a : X.Agrees Y) (b : Y.Agrees Z) : X.Agrees Z :=
  ⟨a.1.trans b.1,fun i h => ((a.2 i h).imp
    (fun t => t.trans (b.2 i (a.1 h)).1) (fun t => t.trans (b.2 i (a.1 h)).2))⟩

variable (p : Phase uid X Y e j) (r : Lists uid s c T row) (f : T = X.dom)
include p r f

theorem Phase.mark : Sluice.Mark row e (addr uid X.rate) (addr uid Y.rate) := by
  refine ⟨fun _ => by rw [p.tip,p.diagonal],?_,?_⟩
  · intro i m h
    obtain ⟨i,u,_,rfl⟩ := r.rows m
    rw [at_uid r.unique,at_uid r.unique,p.fixed i (f ▸ u)]
    exact fun e => h (p.tip.trans (congrArg uid e.symm))
  intro _ i m w
  obtain ⟨i,u,_,rfl⟩ := r.rows m
  rw [at_uid r.unique]
  exact p.range _ (f ▸ u) w

theorem Phase.stage (a : Colored s X) (b : Colored s Y) (φ : Dual F (Fin N → F)) :
    Sluice.Stage row e (addr uid (φ ∘ X.atRow)) (addr uid (φ ∘ Y.atRow)) := by
  intro i m
  obtain ⟨i,u,t,rfl⟩ := r.rows m
  have h : i ∈ X.dom := f ▸ u
  have l : j ∈ T := f.symm ▸ p.hub
  rw [p.tip,at_uid r.unique,at_uid r.unique,r.read _ l (a _ p.hub)]
  simp only [Function.comp_apply]
  rw [← same (b _ (p.dom ▸ h)) t,← same (a _ h) t,p.value _ h,map_sub,map_smul,smul_eq_mul]

end NR15.Flag.Aux.Beam

