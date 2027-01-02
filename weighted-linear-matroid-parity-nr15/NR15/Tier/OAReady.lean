import NR15.Tier.OARecord
import NR15.Root.LexCast
import NR15.Root.Segments
/-! Restrict the global M1 input to its first-kind local problems. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}


def ask (x : Input F) (z : Label F) : Input F :=
  (((x.1.1.1,x.1.1.2.1,z.1),z.2.2.2),x.2)

structure Full (K : Matrix I I F) (h : I → I) (e : I → ℕ) (χ : I → Bool)
    (f : I → F) (ρ : I → ℕ) (x : Input F) : Prop extends Valid K h e χ f ρ x where
  fill : Saturated K h f
  pin : ∃ p, End univ f p

theorem ask_full {x : Input F} {z : Label F} (p : Valid K h e χ f ρ x)
    (u : Section.Cert K h (.first S i c))
    (m : NR15.Root.Flag.slice S c ⊆ Space K h T f)
    (l : Later K (NR15.Root.Flag.slice S c) (T \ S))
    (a : Spells e (.first S i c) z) :
    Full (within S K) (owner u.1 p.stars.idem) (here S e) (here S χ)
      (cut S c) (here S ρ) (ask x z) := by
  refine ⟨⟨?_,p.stars.restrict u.1,fun i j n => p.graded i.val j.val n,
    first_color p.stars p.graded p.single u m l,fun i => p.ranked i.val,
    fun i => a.2.2.2 _ i.property,fun i => p.order i.val,fun i => p.top i.val⟩,
    first_fill p.stars u,first_start u⟩
  refine ⟨fun i j g => Subtype.ext (p.actual.inj g),?_,fun i => p.actual.color _,
    fun i j => p.actual.input _ _,fun i => p.actual.index _⟩
  change Stack.Lists z.1 (univ.image (here S e))
  rw [image_cast,cast_full]
  exact a.1

theorem local_dark (S : Finset I) (χ : I → Bool) :
    #(dark (here S χ) univ) = #(dark χ S) := by
  have a : castOut (dark (here S χ) univ) = dark χ S := by
    ext i
    constructor
    · intro v
      obtain ⟨i,y,rfl⟩ := mem_image.mp v
      exact mem_filter.mpr ⟨i.property,(mem_filter.mp y).2⟩
    intro w
    obtain ⟨m,n⟩ := mem_filter.mp w
    exact (mem_out ⟨i,m⟩).mpr (mem_filter.mpr ⟨mem_univ _,n⟩)
  rw [← a,castOut,card_image_of_injective _ Subtype.val_injective]

end NR15.Tier.OA
