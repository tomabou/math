import NR15.Root.HollowKey

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b c p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

/-- Rows and columns of a compressed square contact test. -/
structure Pile (K : Matrix I I F) (Q : Finset I) (u : O → I → F) (v : J → I → F)
    (H : Matrix O J F) : Prop where
  alt : Alt K
  card : Fintype.card O = Fintype.card J
  supported : ∀ j, On Q (v j)
  entry : ∀ x, On Q x → ∀ j, link K x (v j) = (Hᵀ *ᵥ mark u x) j

/-- Kernel of the contact on the joint zero-output space. -/
def Kernel (K : Matrix I I F) (Q : Finset I) (u : O → I → F) (x : I → F) :=
  On Q x ∧ mark u x = 0 ∧ ∀ y, On Q y → mark u y = 0 → link K y x = 0

theorem rad_of_link (p : On Q x) (q : ∀ y, On Q y → link K y x = 0) : Rad K Q x := by
  refine ⟨p,fun i m => ?_⟩
  simpa only [link,axis_dot] using q (axis F i) (On.single m 1)

theorem Pile.mixed (p : Pile K Q u v H) (q : On Q x) (d : J → F) :
    link K x (mix v d) = mark u x ⬝ᵥ H *ᵥ d := by
  rw [mixed_right p.alt,funext (p.entry _ q),
      dotProduct_transpose_mulVec]

theorem Pile.inject (p : Pile K Q u v H)
    (a : ∀ e, mix v e = 0 → e = 0) (b : Nonsingular K Q) : Half.Inject H := by
  intro d h
  have z := rad_of_link (mix_on p.supported d) fun y q => by
    rw [p.mixed q,h,dotProduct_zero]
  exact a d (b _ z.1 z.2)

theorem Pile.kill (p : Pile K Q u v H) (a : Half.Inject H) (q : Rad K Q x) :
    mark u x = 0 :=
  Half.flip p.card a _ (funext fun j =>
    (p.entry x q.1 j).symm.trans (q.ann p.alt (p.supported j)))

theorem Pile.regular (p : Pile K Q u v H) (a : Half.Inject H)
    (r : ∀ z, ∃ x, On Q x ∧ mark u x = z)
    (w : ∀ x, Kernel K Q u x → ∃ d, x = mix v d) : Nonsingular K Q := by
  intro x s t
  have q : Rad K Q x := ⟨s,t⟩
  obtain ⟨d,e⟩ := w x ⟨s,p.kill a q,fun _ h _ => q.dot h⟩
  have k : H *ᵥ d = 0 := by
    apply dual_zero
    intro y
    obtain ⟨z,h,rfl⟩ := r y
    rw [← p.mixed h,← e]
    exact q.dot h
  rw [e,a d k,mix_zero]

end NR15.Root.Hollow
