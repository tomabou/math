import NR15.Root.DecayBack

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Decay
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Hall Cargo
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T X Q D U : Finset I}
    {h k d : I → I} {χ : I → Bool} {ρ : I → ℕ} {x y z : I} {i j n : ℕ}
    {R V H P J : Finset ℕ} {e e' : ℕ → Role I F} {t : Bool → I}

variable (w : Morph K B h k ρ d S X T)

include w

theorem center_rich (p : x ∈ T) (u : x ≠ k x) (a : χ (k x) = true ∨ Fork k (k x)) :
    χ (h x) = true ∨ Fork h (h x) := by
  have r := (w.out _ p u).2
  by_cases m : h x ∈ X
  · obtain ⟨y,_,v,e,b,_⟩ := w.key p u m
    exact .inr ⟨y,x,e,rfl,by rw [←e];exact v,r,ne_of_apply_ne ρ b.ne⟩
  have f := (w.still _ (w.out _ p u).1 m).2
  rcases a with g|⟨y,z,a,b,c,d,q⟩
  · exact .inl (f ▸ g)
  have y₀ := w.after.all _ p _ a
  have z₀ := w.after.all _ p _ b
  have v : y ≠ k y := by rw [a];exact c
  have l : z ≠ k z := by rw [b];exact d
  have i := (w.class_of y₀ v p u).mp a
  have j := (w.class_of z₀ l p u).mp b
  exact .inr ⟨y,z,i,j,by rw [←i];exact (w.out _ y₀ v).2,
    by rw [←j];exact (w.out _ z₀ l).2,q⟩

theorem retreat_rich (p : x ∈ T) (u : χ x = true ∨ Fork k x) :
    χ (retreat h k T x) = true ∨ Fork h (retreat h k T x) := by
  by_cases a : x = k x
  · obtain ⟨z,v,n⟩ := w.after.arms _ p
    have y := w.after.all _ p _ v
    rw [a.trans v.symm] at u ⊢
    have b : z ≠ k z := by rw [v];exact n
    rw [retreat_center w y b]
    exact center_rich w y b u
  rw [retreat_arm a]
  rcases u with t|⟨y,z,m,_⟩
  · exact Or.inl t
  exact False.elim (a (m.symm.trans ((w.after.idem _).symm.trans (congrArg k m))))

theorem rich_carry (c : AllOrNone h Q) :
    (rich k χ (carry k T Q)).card ≤ (rich h χ Q).card := by
  apply card_le_card_of_injOn (retreat h k T)
  · intro x u
    have y := in_rich.mp u
    exact in_rich.mpr ⟨retreat_closed w c y.1,retreat_rich w (w.carry_sub y.1) y.2⟩
  exact (retreat_inj w).mono (show ↑(rich k χ (carry k T Q)) ⊆ (T : Set I) from
    fun _ e => w.carry_sub (in_rich.mp e).1)

theorem card_carry (c : AllOrNone h Q) :
    (carry k T Q).card ≤ Q.card :=
  card_le_card_of_injOn (retreat h k T) (fun _ m => retreat_closed w c m)
    ((retreat_inj w).mono (fun _ t => w.carry_sub t))

end NR15.Root.Decay
