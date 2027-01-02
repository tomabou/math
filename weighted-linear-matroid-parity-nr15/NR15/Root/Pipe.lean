import NR15.Root.HallRestart
import NR15.Root.RelayAct
import NR15.Gate.Update

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pipe
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F : Type} [Field F] {P Q R V H G S T D E : Finset ℕ}
  {i j k l m n : ℕ} {r : ℕ → ℕ}
  {A B C Y : Columns F} {a b c d u v x y : Col F}

/-- Replicated output rows may be replaced by white rows followed by a common
relay. The representative is either the original index or the extra row. -/
structure Places (R V : Finset ℕ) (r : ℕ → ℕ) : Prop where
  sub : V ⊆ R
  late : ∀ i ∈ R, i ≤ r i
  free : ∀ i ∈ R, r i ≠ i → r i ∉ R
  transit : ∀ i ∈ R, r i ≠ i → i ∈ V
  gap : ∀ i ∈ R, ∀ j ∈ R, i < j → j ≤ r i → r j = r i

def plus (r : ℕ → ℕ) (P : Finset ℕ) := P ∪ P.image r

structure Flow (R : Finset ℕ) (r : ℕ → ℕ) (c d : Col F) : Prop where
  copy : ∀ i ∈ R, d (r i) = c i
  blank : ∀ i ∈ R, r i ≠ i → d i = 0

structure Pulse (R : Finset ℕ) (r : ℕ → ℕ) (j : ℕ) (d : Col F) : Prop where
  one : ∀ i ∈ R, d i = if r i = j then 1 else 0
  blank : ∀ i ∈ R, d (r i) = 0

structure Table (R V : Finset ℕ) (r : ℕ → ℕ) (A B : Columns F) : Prop
    extends Places R V r where
  flow : ∀ j ∈ V, Flow R r (A j) (B j)
  wire : ∀ j ∈ V, r j ≠ j → Pulse R r (r j) (B (r j))

structure Tried (R V : Finset ℕ) (r : ℕ → ℕ) (A B : Columns F)
    (a b c d : Col F) : Prop extends Table R V r A B where
  left : Flow R r a c
  right : Flow R r b d

theorem mem_plus : i ∈ plus r P ↔ i ∈ P ∨ ∃ j ∈ P, r j = i := by
  rw [plus,mem_union,mem_image]

theorem more : P ⊆ plus r P := subset_union_left
theorem lift (h : i ∈ P) : r i ∈ plus r P := mem_plus.mpr (.inr ⟨_,h,rfl⟩)
theorem mono (p : P ⊆ R) : plus r P ⊆ plus r R :=
  union_subset_union p (image_mono _ p)

variable (w : Places R V r)
include w

theorem Places.real (p : P ⊆ R) (i₀ : i ∈ R) : i ∈ plus r P ↔ i ∈ P := by
  refine ⟨fun h => (mem_plus.mp h).elim id ?_,fun h => more h⟩
  rintro ⟨j,m,rfl⟩
  by_cases q : r j = j
  · rwa [q]
  exact (w.free _ (p m) q i₀).elim

theorem Places.sdiff : plus r R \ plus r V = R \ V := by
  ext i
  rw [mem_sdiff,mem_sdiff]
  refine ⟨fun h => ⟨?_,fun m => h.2 (more m)⟩,fun h =>
    ⟨more h.1,fun m => h.2 ((w.real w.sub h.1).mp m)⟩⟩
  rcases mem_plus.mp h.1 with p|⟨j,p,rfl⟩
  · exact p
  by_cases q : r j = j
  · rwa [q]
  exact (h.2 (lift (w.transit _ p q))).elim

theorem Places.narrow (p : P ⊆ R) : Places P (P ∩ V) r :=
  ⟨inter_subset_left,fun _ m => w.late _ (p m),fun _ m q n => w.free _ (p m) q (p n),
    fun _ m q => mem_inter.mpr ⟨m,w.transit _ (p m) q⟩,
    fun _ m _ n => w.gap _ (p m) _ (p n)⟩

end NR15.Root.Pipe
