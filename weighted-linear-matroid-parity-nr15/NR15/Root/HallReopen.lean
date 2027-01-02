import NR15.Root.HallIlluminated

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


/-- The lit prefix and the disjoint remaining subproblems after a successful trial. -/
structure Reopen (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S U : Finset I)
    (R V H : Finset ℕ) (e : ℕ → Role I F) (D : Finset ℕ) (Y : ℕ → Finset I) : Prop
    extends Illuminated K h ρ S U R V H e where
  ready : Yard K h (S ∪ pending D Y)
  free : Disjoint (S ∪ pending D Y) U
  part : ∀ i ∈ D, AllOrNone h (Y i)
  remove : ∀ i ∈ D, Disjoint S (Y i)
  separate : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (Y i) (Y j)
  absent : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∀ l ∈ Y i, ∀ r ∈ Y j, K l r = 0
  hidden : ∀ i ∈ V, ∀ x, Unseen (domain e i) (weight e i) x →
    ∀ l ∈ pending D Y, (K *ᵥ x) l = 0

variable {W : ℕ → Finset I} {f₀ : ℕ → I → F}
variable (r₀ : Raw K h ρ S U R V e) (g₀ : Light R V (logical K e (incoming e)) H)
    (a₀ : Channel K h S V H e D Y f₀) (p : Casts K h D Y f₀ W)
include r₀ g₀ a₀ p

theorem Channel.opened (d : Triangle H (V ∩ H) (logical K e (incoming e)))
    (y : Yard K h (S ∪ pending D Y)) (q : Disjoint (S ∪ pending D Y) U) :
    Reopen K h ρ (litAxes V H e) U (R \ V ∪ litSlots V H e) (litSlots V H e) H e D W := by
  have z := a₀.final_sub p r₀
  refine ⟨r₀.illuminated g₀ d,y.sub z (full_union (r₀.closed H).2 ?_),q.mono_left z,
    fun _ m => a₀.closed p m,fun _ m => (a₀.distinct _ m).mono (r₀.closed H).1 (p.sub m),
    fun _ m _ n r => (a₀.apart _ m _ n r).mono (p.sub m) (p.sub n),
    fun _ m _ n r _ t _ u => a₀.across p m n r t u,?_⟩
  · intro l t j b
    obtain ⟨i,m,v⟩ := mem_biUnion.mp t
    exact mem_biUnion.mpr ⟨_,m,a₀.closed p m _ v _ b⟩
  intro i m x u
  have v := (lit_iff.mp m).1
  exact a₀.hidden p ⟨i,v,r₀.bounded _ v,u⟩

end NR15.Root.Hall
