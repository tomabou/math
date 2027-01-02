import NR15.Root.HallArm

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {k₀ d₀ : I → I} {i₀ j₀ p₀ q₀ : I} {S₀ T₀ U₀ X₀ Y₀ : Finset I}

def removed (h d : I → I) (Y Z : Finset I) :=
  Y.filter (fun i => i ≠ h i ∧ d i ∈ Z)
def original (h d : I → I) (S Y Z : Finset I) :=
  (Y \ removed h d Y Z) ∪ (Z ∩ S)

structure Crossing (K B : Matrix I I F) (h k : I → I) (ρ : I → ℕ) (d : I → I)
    (S X T Q Z : Finset I) : Prop extends Morph K B h k ρ d S X T where
  part : Q ⊆ S
  closed : AllOrNone h Q
  extra : Live k (carry k T Q) Z

variable (w : Crossing K B h k₀ ρ d₀ S X T Q Z)
include w

theorem Crossing.post : Z ⊆ T := w.extra.1.trans w.carry_sub

theorem Crossing.old (p : i₀ ∈ Z) (m : i₀ ∈ S) : i₀ ∈ Q := by
  rcases w.upper w.closed (w.extra.1 p) with y|⟨j,t,u,e⟩
  · exact y
  exact False.elim ((w.fork _ (mem_inter.mp t).1 u).2 (e ▸ m))

theorem Crossing.keep (p : i₀ ∈ X ∩ Q) (n : i₀ = h i₀) :
    i₀ ∈ original h d₀ S (X ∩ Q) Z :=
  mem_union_left _ (mem_sdiff.mpr ⟨p,fun m => (mem_filter.mp m).2.1 n⟩)

theorem Crossing.replaced (p : i₀ ∈ removed h d₀ (X ∩ Q) Z) :
    ∃ j ∈ Z, j ≠ k₀ j ∧ h j = h i₀ ∧ ρ i₀ < ρ j := by
  obtain ⟨t,n,u⟩ := mem_filter.mp p
  obtain ⟨_,j,b,m,e⟩ := fresh_arm w.after.idem w.extra.2.1 u
  have y : d₀ i₀ = k₀ (d₀ i₀) := by_contra fun g =>
    (w.fork _ (mem_inter.mp t).1 n).2 (w.out _ (w.post u) g).1
  have d := w.from_socket (w.post b) m (mem_inter.mp t).1 n (e.trans y.symm)
  exact ⟨_,b,m,d,(w.upper_arm (w.post b) m (mem_inter.mp t).1 n d).1⟩

theorem Crossing.weak : Weak h ρ (X ∩ Q) (original h d₀ S (X ∩ Q) Z) := by
  intro i m
  by_cases t : i ∈ removed h d₀ (X ∩ Q) Z
  · obtain ⟨j,p,a,v,o⟩ := w.replaced t
    exact .inr ⟨j,mem_union_right _ (mem_inter.mpr ⟨p,(w.out _ (w.post p) a).1⟩),v,o⟩
  exact .inl (mem_union_left _ (mem_sdiff.mpr ⟨m,t⟩))

end NR15.Root.Hall
