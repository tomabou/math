import NR15.Root.DecayUnit
import NR15.Root.HallRestart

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


variable {f a : I → F}

variable {Z : Finset I} {Y : ℕ → Finset I} {v : ℕ → I → F}
    (w : Passage K B h k ρ d S U T Z R V e t P)
    (mv : Moved K t R V P e v)
    (cs : Casts B k (change P V e) (reserve k T e) (fun i => K *ᵥ v i) Y)

include w
theorem filled (p : j ∈ change P V e) : Filled K h (e j).area (weight e j) := by
  obtain ⟨c,m⟩ := mem_change.mp p
  have g := w.valid _ (mem_inter.mp c).2
  obtain ⟨_,_,_,_,_,_,q⟩ := unpack m
  rw [weight,q]
  rw [q] at g
  exact g.1.2.2

include mv cs
theorem many (p : j ∈ change P V e) (q : (Y j).Nonempty) (closed : AllOrNone k (Y j)) :
    ¬∃ x, UnitStar h x (e j).area := by
  rintro ⟨x,c⟩
  have h₀ := (mem_change.mp p).1
  have t₀ := (mem_inter.mp h₀).2
  have b := w.picked.live _ h₀
  obtain ⟨z,g,a,m⟩ := c.subset b.2.1 (b.2.2.mono (subset_inter (Subset.refl _) b.1))
  rw [inter_eq_left.mpr b.1] at m
  have i : z ∈ pieces P V e := mem_biUnion.mpr ⟨_,h₀,by rw [m];simp⟩
  obtain ⟨o,o₀⟩ := q
  obtain ⟨L,l⟩ := cs.each _ p
  obtain ⟨y,r,u,n,d₀⟩ := mem_carry.mp (l.narrow o₀)
  have y₀ := w.route.out _ r n
  have y₁ := (c.2 _).mp u
  have z₁ := (c.2 _).mp g
  have z₀ : z ≠ h z := by rw [z₁];exact a
  obtain ⟨r₁,t₁⟩ := w.route.later _ i z₀ _ y₀.1 (y₁.trans z₁.symm) y₀.2
  have y₂ := r₁.mp ⟨r,n⟩
  have bx := high (w.yard.sub (w.bounded _ t₀) (w.valid _ t₀).closed) c (filled w p)
    g u a (by rw [←y₁];exact y₀.2) (ne_of_apply_ne _ y₂.ne)
  have y₃ := mv.rays _ h₀
  rw [m] at y₃
  have z₂ := catches y₃ bx
  have dark := l.dark (k y) (closed _ o₀ _ (by
    rcases d₀ with rfl|rfl; rfl; exact w.route.after.idem _))
  rw [t₁ y₂,(w.route.fork _ i z₀).1.at_row] at dark
  exact z₂ dark

end NR15.Root.Decay
