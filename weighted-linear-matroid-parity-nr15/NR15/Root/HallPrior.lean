import NR15.Root.HallCarry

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

variable (w : Morph K B h k₀ ρ d₀ S X T)
include w

theorem Morph.before_carry (s : AllOrNone h Q) (c : Q ⊆ S) (d : Disjoint Q X) :
    Yard B h Q ∧ AllOrNone k₀ Q := by
  obtain ⟨p,a⟩ := w.stationary s c d
  have g := w.after.sub (w.carry_sub (Q:=Q)) (w.carry_closed s)
  rw [p] at g
  exact ⟨⟨w.after.form,w.before.idem,s,fun _ m => w.before.arms _ (c m),
    fun _ y => g.fresh _ ⟨y.1,rechoice w.before.idem y.2.1 (fun _ b => (a _ (y.1 b)).symm),
      y.2.2⟩⟩,g.all⟩

theorem Morph.upper (s : AllOrNone h Q) (p : i₀ ∈ carry k₀ T Q) :
    i₀ ∈ Q ∨ ∃ l ∈ X ∩ Q, l ≠ h l ∧ i₀ = d₀ l := by
  obtain ⟨j,m,n,c,rfl|rfl⟩ := mem_carry.mp p
  · by_cases y : h j ∈ X
    · obtain ⟨l,t,u,e,_,d⟩ := w.key m c y
      exact .inr ⟨_,mem_inter.mpr ⟨t,s _ n _ e⟩,u,d⟩
    exact .inl (((w.still _ (w.out _ m c).1 y).2).symm ▸ s _ n _ (w.before.idem _))
  exact .inl n

theorem Morph.separate : Disjoint X T := by
  refine disjoint_left.mpr ?_
  intro i s m
  by_cases n : i = k₀ i
  · obtain ⟨j,p,v⟩ := w.after.arms i m
    have c := w.after.all _ m _ p
    have d : j ≠ k₀ j := by rwa [p]
    have q := (w.out _ c d).1
    by_cases h₀ : h j ∈ X
    · obtain ⟨l,t,u,_,_,e⟩ := w.key c d h₀
      exact (w.fork _ t u).2 ((e.symm.trans (p.trans n.symm)).symm ▸ w.inside s)
    exact h₀ (((w.still _ q h₀).2.symm.trans (p.trans n.symm)).symm ▸ s)
  obtain ⟨q,r⟩ := w.out _ m n
  exact lt_irrefl _ ((w.later _ s r _ q rfl r).1.mp ⟨m,n⟩)

theorem Morph.carry_all : carry k₀ T S = T := by
  refine Subset.antisymm w.carry_sub ?_
  intro i m
  obtain ⟨j,p,v⟩ := w.after.arms _ m
  have c := w.after.all _ m _ p
  have d : j ≠ k₀ j := by rwa [p]
  have b := (w.out _ c d).1
  exact w.carry_closed w.before.all _ ((w.in_carry w.before.all c d).mpr b) _ p.symm

end NR15.Root.Hall
