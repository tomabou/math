import NR15.Root.HallTwin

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

structure Trial (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S U : Finset I)
    (R V : Finset ℕ) (e : ℕ → Role I F) (t : Bool → I) : Prop extends
    File K h ρ S U R V e where
  distinct : Function.Injective t
  freed : ∀ α, t α ∉ S ∪ U
  pair : ∀ α β, K (t α) (t β) = 0
  bound : ∀ i ∈ V, ∀ α, ∀ x, Unseen (domain e i) (weight e i) x → (K *ᵥ x) (t α) = 0

def test (K : Matrix I I F) (V : Finset ℕ) (e : ℕ → Role I F) (t : Bool → I)
    (v : ℕ → I → F) := DP.Pair V (logical K e v) (terminal K e (t true)) (terminal K e (t false))

variable (w : Trial K h ρ S U R V e t)
include w

theorem Trial.plan (s : P ⊆ R) (n : (P \ V).card = 2) (d : Separated e P) :
    Bay.Plan K P V (domain e) (out e) (weight e) t := by
  refine ⟨w.yard.form,n,fun _ m => w.ends (s m),?_,?_,
    fun _ m => w.zone_source (sdiff_subset_sdiff s (Subset.refl _) m),
    w.distinct,w.pair,?_,?_⟩
  · exact fun _ m _ n l => (d _ m _ n l).mono (w.contains (s m)) (w.contains (s n))
  · intro i m α z
    have t₀ := w.contains (s m) z
    apply w.freed α
    by_cases v : i ∈ V
    · exact mem_union_left _ (w.bounded _ v t₀)
    obtain ⟨l,u,p⟩ := w.source i (mem_sdiff.mpr ⟨s m,v⟩)
    rw [p,area,mem_singleton] at t₀
    exact mem_union_right _ (t₀.symm ▸ u)
  · exact fun _ m _ n l _ _ => w.wall (s m) (s n) l (d _ m _ n l)
  intro i m α x g
  by_cases v : i ∈ V
  · exact w.bound _ v _ _ g
  rw [w.solo (mem_sdiff.mpr ⟨s m,v⟩) g,mulVec_zero]
  rfl

theorem Trial.display (s : P ⊆ R) (d : Separated e P) (v : ℕ → I → F) :
    Bay.Display K P V (out e) v t (logical K e v) (terminal K e (t true))
      (terminal K e (t false)) := by
  refine ⟨?_,?_,fun _ _ => rfl,fun _ _ => rfl⟩
  · intro j _
    simp [logical,Tilt.col,patchRow]
  intro j z i m n
  exact (w.entry (s m) (s (mem_inter.mp z).1) (d _ m _ (mem_inter.mp z).1 n)).symm

end NR15.Root.Hall
