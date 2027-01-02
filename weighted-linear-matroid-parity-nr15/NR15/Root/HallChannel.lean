import NR15.Root.HallTogether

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

variable {W : ℕ → Finset I} {f₀ : ℕ → I → F}

structure Channel (K : Matrix I I F) (h : I → I) (S : Finset I) (V H : Finset ℕ)
    (e : ℕ → Role I F) (J : Finset ℕ) (Y : ℕ → Finset I) (f : ℕ → I → F) : Prop where
  post : ∀ j ∈ J, Yard K h (Y j)
  distinct : ∀ j ∈ J, Disjoint S (Y j)
  apart : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (Y i) (Y j)
  prior : ∀ j ∈ J, ∀ x ∈ resident e V S, ∀ y, Unseen (Y j) (f j) y → Hollow.link K x y = 0
  face : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x y, Unseen (Y i) (f i) x → Unseen (Y j) (f j) y →
    Hollow.link K x y = 0
  flow : ∀ i ∈ H, ∀ j ∈ J, ∀ y ∈ Space K h (Y j) (f j), (K *ᵥ y) (out e i) = 0

structure Casts (K : Matrix I I F) (h : I → I) (J : Finset ℕ)
    (Y : ℕ → Finset I) (f : ℕ → I → F) (W : ℕ → Finset I) : Prop where
  each : ∀ j ∈ J, ∃ G, Reached K h (Y j) (f j) (Y j) G (W j)

def cleared (J : Finset ℕ) (Y W : ℕ → Finset I) :=
  J.biUnion (fun j => Y j \ W j)
def pending (J : Finset ℕ) (W : ℕ → Finset I) := J.biUnion W

theorem on_lit (r₀ : Raw K h ρ S U R V e)
    (g : Light R V (logical K e (incoming e)) H)
    (o : ∀ x ∈ resident e V S, Hollow.link K x y = 0)
    (a : ∀ i ∈ H, (K *ᵥ y) (out e i) = 0) :
    ∀ l ∈ litAxes V H e ∪ U, (K *ᵥ y) l = 0 := by
  intro l m
  rcases mem_union.mp m with v|v
  · obtain ⟨i,p,d⟩ := mem_biUnion.mp v
    obtain ⟨s,j,t,e'⟩ := lit_iff.mp p
    refine r₀.outline s (fun k n _ x z => o _ ⟨k,n,r₀.bounded _ n,z⟩) ?_ l d
    intro k n q
    rcases r₀.reuse g t n (q.trans e') with u|u
    · exact a _ u
    rw [u]; exact a _ (mem_inter.mp t).2
  obtain ⟨j,n,z⟩ := r₀.units _ v
  have y₀ := a _ (g.base n)
  rw [out,z] at y₀
  exact y₀

end NR15.Root.Hall
