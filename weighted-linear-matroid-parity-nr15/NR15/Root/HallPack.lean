import NR15.Root.HallApply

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


variable {e' : ℕ → Role I F} {q : Section I F}

/-- One contiguous block of transit positions. -/
structure Pack (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (q : Section I F)
    (J : Finset ℕ) (e : ℕ → Role I F) : Prop where
  some : J.Nonempty
  localAt : ∀ i ∈ J, On (e i).area (weight e i)
  valid : ∀ i ∈ J, (e i).Valid K h ρ
  region : ∀ i ∈ J, (e i).region = q
  first : ∀ i ∈ J, ∀ T l g L u N, e i = .first T l g L u N →
    ∀ w ∈ L, ∃ j ∈ J, i < j ∧ ∃ L' N', e j = .first T l g L' w N'
  base : ∀ i ∈ J, ∀ T l g L u N, e i = .first T l g L u N →
    ∃ j ∈ J, ∃ L' w, e j = .first T l g L' w []
  second : ∀ i ∈ J, ∀ T l m, e i = .second T l m →
    ∀ j ∈ T, j ≠ l → ∃ k ∈ J, e k = .second T l j ∧
      (ρ m < ρ j → i < k) ∧ (i < k → ρ m ≤ ρ j)
  unique : ∀ i ∈ J, ∀ j ∈ J, ∀ T l m, e i = .second T l m → e j = .second T l m → i = j

variable (d₀₀ : Pack K h ρ q J e)
include d₀₀

theorem Pack.area (u : i ∈ J) : (e i).area = q.axes := by
  rw [← d₀₀.region _ u]
  have v := d₀₀.valid i u
  cases p : e i <;> rw [p] at v
  · cases v
  all_goals rfl

theorem Pack.all : AllOrNone h q.axes := by
  obtain ⟨i,d⟩ := d₀₀.some
  rw [← d₀₀.area d]
  exact (d₀₀.valid _ d).closed

theorem Pack.free (u : i ∈ J) (a : Flag.Later K q.W S)
    (p : Unseen (domain e i) (weight e i) x) (r : l ∈ S) :
    (K *ᵥ x) l = 0 := by
  rw [← d₀₀.region _ u] at a
  have h := d₀₀.valid _ u
  rw [domain,weight] at p
  cases w : e i <;> rw [w] at a p h
  · cases h
  · exact a x p _ r
  next T a₀ m =>
    rw [unseen_pair p,mulVec_smul,Pi.smul_apply,mulVec,a (axis F a₀) (Set.mem_singleton _) _ r,smul_zero]

end NR15.Root.Hall
