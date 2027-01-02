import NR15.Root.TendGather

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tend
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Hall Cargo
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T X Q D U : Finset I}
    {h k d : I → I} {χ : I → Bool} {ρ : I → ℕ} {x y z : I} {i j n : ℕ}
    {R V H P J : Finset ℕ} {e e' : ℕ → Role I F} {t : Bool → I}


variable {f a : I → F}

open Display Carrier
variable {Z A A₁ W : Finset I} {Y : ℕ → Finset I} {v : ℕ → I → F}
    {D₀ : Port.Factors F} {r : ℕ → ℕ} {o : I → ℕ} {L : Mem Bool} {f₀ f₁ : Mem ℕ}
    {c₀ c₁ : Cargo.Canvas F} {s s₁ s₂ : Stack} {m l p q p₁ q₁ X₀ r₀ N : ℕ}
    {E : Gate.Board} {b b' : Cards F} {ε : ℝ} {δ : 0 < ε}
    {ℒ : Grid F} {z₀ : Carrier.Notes F} {desk : Cargo.Desk F}
    {permit : ℕ → Finset I → Prop} {J₁ : Job F (TF.Request F) (Loom.Package F)}

structure Palette (o : I → ℕ) (S T : Finset I) (h k : I → I)
    (f g : Mem ℕ) (L : Mem Bool) : Prop where
  inj : Set.InjOn o S
  inj' : Set.InjOn o T
  old : Vault.Names o h S f
  fresh : Vault.Names o k T g
  lamp : ∀ x ∈ S, x ≠ h x → (L (o x) = true ↔ x ∈ T)

variable (w : Morph K B h k ρ d S X T) (y₀ : Palette o S T h k f₀ f₁ L)
include w y₀

theorem picked (r : x ∈ S) :
    take ((f₀,L,f₁),s) (o x) = true ↔ (x ∈ T ∧ x ≠ k x) := by
  simp only [take,Bool.and_eq_true,decide_eq_true_eq,y₀.old x r]
  constructor
  · rintro ⟨⟨d,l⟩,m⟩
    have g := (y₀.lamp _ r (fun h => d (congrArg o h.symm))).mp l
    rw [y₀.fresh _ g] at m
    exact ⟨g,fun h => m (congrArg o h.symm)⟩
  rintro ⟨q,n⟩
  have c := (w.out _ q n).2
  rw [y₀.fresh _ q]
  exact ⟨⟨fun p => c (y₀.inj r (w.before.hub r) p.symm),
    (y₀.lamp _ r c).mpr q⟩,fun p => n (y₀.inj' q (w.after.hub q) p.symm)⟩

theorem points (u : Q ⊆ S) (z : Vault.Pointed o Q s) :
    Vault.Pointed o (carry k T Q) (gather ((f₀,L,f₁),s)) := by
  have eq : (support s).biUnion (output ((f₀,L,f₁),s)) = (carry k T Q).image o := by
    rw [z.2.1]
    ext n
    constructor
    · intro h₀
      obtain ⟨m,b,d⟩ := mem_biUnion.mp h₀
      obtain ⟨x,q,rfl⟩ := mem_image.mp b
      dsimp only [output] at d
      split at d
      next a =>
        obtain ⟨j,c⟩ := (picked w y₀ (u q)).mp a
        rw [y₀.fresh _ j] at d
        rcases mem_insert.mp d with e|e
        · exact mem_image.mpr ⟨_,mem_carry.mpr ⟨_,j,q,c,.inl rfl⟩,e.symm⟩
        exact mem_image.mpr ⟨_,mem_carry.mpr ⟨_,j,q,c,.inr rfl⟩,(mem_singleton.mp e).symm⟩
      exact False.elim (notMem_empty _ d)
    intro a
    obtain ⟨x,q,rfl⟩ := mem_image.mp a
    obtain ⟨z,t,v,n,b⟩ := mem_carry.mp q
    refine mem_biUnion.mpr ⟨o z,mem_image_of_mem _ v,?_⟩
    dsimp only [output]
    rw [ite_eq_left ((picked w y₀ (u v)).mpr ⟨t,n⟩),y₀.fresh _ t]
    rcases b with rfl|rfl <;> simp
  exact ⟨y₀.inj'.mono (show ↑(carry k T Q) ⊆ (T : Set I) from w.carry_sub),
    eq ▸ (gathered ((f₀,L,f₁),s))⟩

end NR15.Root.Tend
