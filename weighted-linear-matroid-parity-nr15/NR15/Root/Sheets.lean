import NR15.Root.LowMotion

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

/-- The ordinary classes are represented by their minimum index.
New columns get fresh larger names and never have physical rows. -/
structure Sheet (F : Type) where
  free : ℕ
  named : Finset ℕ
  live : Finset ℕ
  cols : Columns F
  link : ℕ → ℕ
  ink : ℕ → Bool
  paint : ℕ → Bool
  expression : ℕ → Tag F

namespace Sheet
variable {x y z : Sheet F}

def Fits (x : Sheet F) (A : Columns F) : Prop :=
  ∀ i ∈ x.named, A i 1 = value A (x.expression i) ∧ ∀ j, j ≠ 1 → A i j = x.cols i j

structure Paper (X : Finset ℕ) (x : Sheet F) : Prop where
  early : ∀ i ∈ x.named, i < x.free
  separate : ∀ i ∈ x.live, 1 < i ∧ i < x.free ∧ i ∉ x.named
  placeholder : ∀ i, x.cols i 1 = 0
  normal : ∀ i ∈ x.named, Present (Symbol.normal X) (x.cols i)
  upper : ∀ i ∈ x.named, ∀ j ∈ X, i ≤ j → x.cols i j = 0
  match_ : ∀ i ∈ x.named, ∀ k ∈ Symbol.normal X, x.cols i k ≠ 0 → x.ink i = x.paint k
  via : X ⊆ x.named
  untouched : ∀ i, i ∉ x.named → x.link i = i

def Good (X : Finset ℕ) (x : Sheet F) :=
  Paper X x ∧ Registry (shell X) X X ∅ x.named x.cols x.link

structure Extends (x y : Sheet F) : Prop where
  sub : x.named ⊆ y.named
  live : y.live ⊆ x.live
  later : x.free ≤ y.free
  values : ∀ i ∈ x.named, y.cols i = x.cols i
  tagged : ∀ i ∈ x.named, y.expression i = x.expression i
  merge : Follows x.link y.link
  mono : ∀ i ∈ x.named, y.ink i = x.ink i
  paint : y.paint = x.paint

theorem Extends.refl (x : Sheet F) : Extends x x :=
  ⟨Subset.refl _,Subset.refl _,le_rfl,fun _ _ => rfl,fun _ _ => rfl,.refl _,fun _ _ => rfl,rfl⟩

theorem Extends.trans (a : Extends x y) (b : Extends y z) : Extends x z :=
  ⟨a.sub.trans b.sub,b.live.trans a.live,a.later.trans b.later,
    fun _ m => (b.values _ (a.sub m)).trans (a.values _ m),
    fun _ m => (b.tagged _ (a.sub m)).trans (a.tagged _ m),
    a.merge.trans b.merge,fun _ m => (b.mono _ (a.sub m)).trans (a.mono _ m),
    b.paint.trans a.paint⟩

theorem Extends.fits (a : Extends x y) (p : Fits y A) : Fits x A := by
  intro i m
  rw [← a.values _ m,← a.tagged _ m]
  exact p i (a.sub m)

theorem Paper.zero (a : Paper X x) : Fits x x.cols := by
  intro i _
  exact ⟨by simp [value,a.placeholder],fun _ _ => rfl⟩

theorem Paper.keep (a : Paper X x) (Z : Finset ℕ) : keep Z x.cols = ∅ := by
  simp [Symbol.keep,a.placeholder]

theorem Paper.allLost (a : Paper X x) (L : Log F) : award x.cols L = none := by
  induction L with
  | nil => rfl
  | cons e L ih => simp [award_step,value,a.placeholder,ih]

theorem Good.all (a : Good X x) : ∀ i, x.link i ≤ i := by
  intro i
  by_cases m : i ∈ x.named
  · exact a.2.low _ m
  exact (a.1.untouched i m).le

theorem Good.extended (a : Good X x) (p : Paper X y) (h : Extends x y) :
    Registry (shell X) X X ∅ y.named y.cols x.link := by
  have e (i) (t : i ∈ X) : y.cols i = x.cols i := h.values _ (a.1.via t)
  have b := a.2.board
  have g := b.open_
  refine ⟨⟨?_,?_,fun i _ => a.all i⟩,
    ⟨⟨g.sub,?_,?_,g.first⟩,b.zero,b.one,b.all,b.part,b.disj,?_,by simp⟩,
    p.via,p.normal,p.upper,?_⟩
  · intro i m
    by_cases q : i ∈ x.named
    · exact h.sub (a.2.mem _ q)
    rwa [a.1.untouched _ q]
  · intro i _
    by_cases q : i ∈ x.named
    · exact a.2.fixed _ q
    simp [a.1.untouched _ q]
  · intro i m; rw [e _ m]; exact g.dag _ m
  · intro i m; rw [e _ m]; exact g.live _ m
  · intro i m; exact p.normal _ (p.via m)
  intro i t
  by_cases q : i ∈ x.named
  · rw [h.values _ q,h.values _ (a.2.mem _ q)]
    exact a.2.old _ q
  rw [a.1.untouched _ q]
  exact ⟨1,Line.refl _ _ _⟩

end Sheet

end Symbol
end NR15.Root.Flag
