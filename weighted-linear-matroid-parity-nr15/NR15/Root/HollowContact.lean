import NR15.Root.HollowSpan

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

variable {E : J → Finset I} {s : J → I → F}

abbrev Contacts (K : Matrix I I F) (Q : Finset I) (u : O → I → F) (x : I → F)
    (t : O → F) := ∀ i ∈ Q, (K *ᵥ x) i = mix u t i

theorem Contacts.linked {t : O → F} (a : Contacts K Q u x t) (h : On Q y) :
    link K y x = mark u y ⬝ᵥ t :=
  (dot_on h a).trans (mixed y u t)

theorem Pile.of_axes (a : Alt K) (c : Fintype.card O = Fintype.card J)
    (m : ∀ j, On Q (v j)) (t : ∀ j, Contacts K Q u (v j) (Hᵀ j)) :
    Pile K Q u v H where
  alt := a
  card := c
  supported := m
  entry := fun _ h j => ((t j).linked h).trans (dotProduct_comm _ _)

theorem Rooms.forced (b : Rooms K Q E s u) (p : Pile K Q u v H)
    (h : ∀ j, Rad K (E j) (v j)) (o : ∀ j, s j ⬝ᵥ v j = 0)
    (n : ∀ j, v j ≠ 0) (r : Nonsingular K Q)
    (g : ∀ j x, Rad K (E j) x → s j ⬝ᵥ x = 0 → ∃ t, Contacts K Q u x t) :
    ∀ j, Ray K (E j) (s j) (v j) := by
  have e := fun j => (h j).1
  have y := p.inject (independent e n b.apart) r
  refine fun j => ⟨h j,o j,n j,fun x d w => ?_⟩
  obtain ⟨t,ht⟩ := g j x d w
  obtain ⟨l,hl⟩ := p.resolve y r (d.1.mono (b.inside j)) ⟨t,fun _ u => ht.linked u⟩
  exact ⟨l j,localize e b.apart j d.1 hl⟩

theorem mark_onto (g : ∀ i, ∃ y, On Q y ∧ u i ⬝ᵥ y ≠ 0 ∧ ∀ j, j ≠ i → u j ⬝ᵥ y = 0) :
    ∀ z, ∃ x, On Q x ∧ mark u x = z := by
  classical
  choose y h n k using g
  intro z
  let t := fun i => z i / (u i ⬝ᵥ y i)
  refine ⟨mix y t,mix_on h t,?_⟩
  ext i
  rw [mark,mixed,dotProduct_comm]
  apply Eq.trans (sum_eq_single_of_mem i (mem_univ _)
    (f:=fun j => t j * mark y (u i) j) ?_)
  · rw [mark,dotProduct_comm]
    exact div_mul_cancel₀ _ (n _)
  intro j _ e
  rw [mark,dotProduct_comm,k _ _ e.symm,mul_zero]

end NR15.Root.Hollow
