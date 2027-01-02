import NR15.Root.BayRead

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Bay
open NR53 NR15.Run NR15.Root.Hollow Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {p : ℕ → I} {f v : ℕ → I → F} {D Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q : Finset I} {i j k : ℕ} {l m : I} {α β : Bool}
    {x y z g : I → F}

variable (w : Plan K P V D p f t) (q : Chosen K P V D Y)


structure Display (K : Matrix I I F) (P V : Finset ℕ) (p : ℕ → I)
    (v : ℕ → I → F) (t : Bool → I) (A : Columns F) (a b : Col F) : Prop where
  skip : ∀ j ∈ P ∩ V, A j j = 0
  across : ∀ j ∈ P ∩ V, ∀ i ∈ P, i ≠ j → (K *ᵥ v j) (p i) = A j i
  top : ∀ i ∈ P, K (p i) (t true) = a i
  bottom : ∀ i ∈ P, K (p i) (t false) = b i

structure At (K : Matrix I I F) (P V : Finset ℕ) (Y : ℕ → Finset I)
    (f v : ℕ → I → F) : Prop where
  radical : ∀ j ∈ P ∩ V, Rad K (Y j) (v j)
  quiet : ∀ j ∈ P ∩ V, f j ⬝ᵥ v j = 0
  nonzero : ∀ j ∈ P ∩ V, v j ≠ 0

def Rays (K : Matrix I I F) (P V : Finset ℕ) (Y : ℕ → Finset I)
    (f v : ℕ → I → F) := ∀ j ∈ P ∩ V, Ray K (Y j) (f j) (v j)

theorem Rays.atSlot (r : Rays K P V Y f v) : At K P V Y f v :=
  ⟨fun _ n => (r _ n).rad,fun _ n => (r _ n).orth,fun _ n => (r _ n).ne⟩

theorem Chosen.take (q : Chosen K P V D Y) (f : ℕ → I → F) : ∃ v, At K P V Y f v := by
  have a (j : ℕ) : ∃ x, j ∈ P ∩ V → Rad K (Y j) x ∧ f j ⬝ᵥ x = 0 ∧ x ≠ 0 := by
    by_cases p : j ∈ P ∩ V
    · obtain ⟨x,t⟩ := q.flat _ p (f j)
      exact ⟨x,fun _ => t⟩
    exact ⟨0,fun h => False.elim (p h)⟩
  choose v hv using a
  exact ⟨v,fun _ t => (hv _ t).1,fun _ t => (hv _ t).2.1,fun _ t => (hv _ t).2.2⟩

include w q

theorem Plan.pile (r : At K P V Y f v) (z : Display K P V p v t A a b) :
    Pile K (whole P Y t) (stamp P Y f) (shaft P V v t) (table P V A a b) := by
  refine .of_axes w.alt (Hollow.card_eq w.two) ?_ ?_
  · rintro (j|α)
    · exact (r.radical _ j.property).1.mono (sub_whole (mem_inter.mp j.property).1)
    exact on_axis (mem_aux t α)
  rintro (j|α)
  · exact w.transit q j.property (r.radical _ j.property) (r.quiet _ j.property)
      (z.skip _ j.property) (z.across _ j.property)
  cases α
  · exact w.tip q false z.bottom
  exact w.tip q true z.top

end NR15.Root.Bay
