import NR15.Tier.OAAppend
/-! Each nonempty reached first section has a monochrome source.
It is proportional to a physical input or to a suffix row. -/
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

open NR53.Skew.Hubs (MonoRow)
variable {χ : I → Bool}

theorem local_color (e : End S c (axis F i))
    (a : ∀ x ∈ NR15.Root.Flag.slice S c, g ⬝ᵥ x = 0)
    (o : ∃ j ∈ S, g j ≠ 0) (w : ∃ b, MonoRow χ b g) :
    ∃ b, MonoRow (here S χ) b (cut S c) := by
  obtain ⟨j,m,y⟩ := o
  have n : g ⬝ᵥ (axis F i) ≠ 0 := fun b => y (e.off a b j m)
  obtain ⟨b,u⟩ := w
  refine ⟨b,fun k p => u k.val ?_⟩
  have q := a _ (e.correction (on_axis k.property))
  rw [dotProduct_sub,dot_axis,dotProduct_smul,dot_axis,smul_eq_mul,sub_eq_zero] at q
  rw [q]
  exact mul_ne_zero p n

theorem first_color (s : Stars K h) (k : Graded K χ Bool.not)
    (q : ∃ i, MonoRow χ i f)
    (u : Section.Cert K h (.first S i c))
    (m : NR15.Root.Flag.slice S c ⊆ Space K h T f)
    (l : Later K (NR15.Root.Flag.slice S c) (T \ S)) :
    ∃ b, MonoRow (here S χ) b (cut S c) := by
  have e := u.2.1
  rcases exit_or_start s u m with ⟨j,t,r⟩|o
  · exact local_color e (fun _ z => l _ z j t) r ⟨_,k j⟩
  exact local_color e (fun _ z => Space.orth s (m z)) o q

theorem first_start (u : Section.Cert K h (.first S i c)) :
    ∃ p, End univ (cut S c) p := by
  have y := u.2.1.on
  exact ⟨cut S (axis F i),fun _ n => False.elim (n (mem_univ _)),
    (dot_cut y c).symm.trans u.2.1.norm⟩

theorem first_fill (s : Stars K h) (u : Section.Cert K h (.first S i c)) :
    Saturated (within S K) (owner u.1 s.idem) (cut S c) := by
  have z := filled_restrict u.2.2 (Subset.refl _) u.1 s.idem
  have m : castIn S S = univ := by ext; simp
  rw [m] at z
  obtain ⟨_,e⟩ := first_start u
  exact saturated z e

end NR15.Tier.OA
