import NR15.Flag.OrderedReindex
import NR15.Flag.OrderedLinear
import NR15.Flag.OrderedStutter
import NR15.Flag.OrderedLeaf

/-! Fixed-size dictionary per part. Labels are for the proof of
decoding. A physical column can be stored by its slot in the current
product rather than by a dense coordinate vector. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {u n : ℕ} {a b : ℤ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

def place (n : ℕ) : Option (Fin n) → ℕ
  | none => 0
  | some j => n-j.val

structure Ledger (F : Type) [Field F] (N : ℕ) (L : Type) where
  n : ℕ
  column : Fin n → Fin N → F
  marks : Fin n → Finset L
  tint : Fin n → ℤ
  price : Fin n → ℤ

namespace Ledger
variable {d : Ledger F N L} {q : Tagged F (Fin N) L}

abbrev Slot (d : Ledger F N L) := Option (Fin d.n)

def slides (d : Ledger F N L) := extra 0 d.column
def issues (d : Ledger F N L) := extra ∅ d.marks

structure Valid (d : Ledger F N L) (q : Tagged F (Fin N) L) (j : Fin N)
    (p s : Fin N → ℤ) : Prop where
  pack : Box q j none d.slides d.issues (place d.n)
  hues : ∀ i, solid s (d.tint i) (d.column i)
  prices : ∀ i, solid p (d.price i) (d.column i)

theorem Valid.painted (b : Valid d q i p s) :
    ∀ u, u ≠ none → mono s (d.slides u) := by
  rintro (_|j) t
  · exact (t rfl).elim
  exact ⟨_,b.hues j⟩

theorem Valid.priced (b : Valid d q i p s) :
    ∀ u, u ≠ none → mono p (d.slides u) := by
  rintro (_|j) t
  · exact (t rfl).elim
  exact ⟨_,b.prices j⟩

def initial (F : Type) [Field F] (p s : Fin N → ℤ) (l : L) (i : Fin N) :
    Ledger F N L := ⟨1,fun _ => axis F i,fun _ => {l},fun _ => s i,fun _ => p i⟩

theorem begin_at [Fintype U] (a : Data A τ f pay R p s h P T)
    (m : k ∈ T) (b : ∀ l, (h l).2.1 = 0) :
    ∃ l, Valid (initial F p s l (R.tip (tipAt R τ f l)))
       (leafTags R τ f p s k) (R.hub k) p s := by
  obtain ⟨l,m₁,u,t⟩ := a.initial b k m
  let x := R.tip (tipAt R τ f l)
  have m₂ : x ≠ R.hub k := by
    rw [← m₁]
    exact R.diff _
  have col (p : Fin N → ℤ) : solid p (p x) (axis F x) := by
    intro i g
    exact congrArg p (by_contradiction fun n => g (by simp [axis,n]))
  refine ⟨l,?_,fun _ => col s,fun _ => col p⟩
  rw [t]
  let e := Equiv.optionCongr (Equiv.ofUnique (Fin 1) Unit)
  have v := (Single.leaf (F:=F) (p:=p) (s:=s) (d:=l)
    (G:={i | R.ofAxis i = k}) m₁ m₂ u).reindex e (o:=none) rfl
  have eq : single _ 0 (1 : ℕ) ∘ e = place 1 := by
    funext i
    cases i with
    | none => rfl
    | some j =>
      change 1 = 1-j.val
      omega
  rw [eq] at v
  have cols : single _ 0 (axis F x) ∘ e = (initial F p s l x).slides := by
    funext i; cases i <;> rfl
  have tags : single _ ∅ ({l} : Finset L) ∘ e = (initial F p s l x).issues := by
    funext i; cases i <;> rfl
  rw [cols,tags] at v
  exact v

end Ledger
end NR15.Flag.Ordered
