import NR15.Root.BayQuiet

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


structure Near (K : Matrix I I F) (P : Finset ℕ) (D : ℕ → Finset I)
    (f : ℕ → I → F) (t : Bool → I) (j : ℕ) (y : I → F) : Prop where
  bound : ∀ α, (K *ᵥ y) (t α) = 0
  level : ∀ i ∈ P, i ≠ j → ∀ x, Unseen (D i) (f i) x → Hollow.link K x y = 0

def Wing (K : Matrix I I F) (P : Finset ℕ) (D Y : ℕ → Finset I)
    (f : ℕ → I → F) (t : Bool → I) (j : ℕ) (U : Finset I) :=
  ∀ y, Unseen (Y j ∪ U) (f j) y → Near K P D f t j y

include w q

theorem Plan.window (h : j ∈ P ∩ V) (u : Wing K P D Y f t j U) :
    Window K U (inputs P V Y t) (sense P V f) (.inl ⟨j,h⟩) := by
  refine ⟨q.flat _ h,?_⟩
  rintro (i|α) n x y a b
  · have g := (mem_inter.mp i.property).1
    rw [Hollow.link,w.alt.skew,← Hollow.link,
      (u _ a).level _ g (fun r => n (congrArg Sum.inl (Subtype.ext r))) _
        ⟨b.1.mono (q.sub _ g),b.2⟩,neg_zero]
  rw [Hollow.link,w.alt.skew,← Hollow.link,against b.1 ((u _ a).bound α),neg_zero]

theorem Plan.wide (u : Wing K P D Y f t j U) (s : T ⊆ U)
    (r : Rad K (Y j ∪ T) y) (o : f j ⬝ᵥ y = 0)
    (z : c j = 0) (b : ∀ i ∈ P, i ≠ j → (K *ᵥ y) (p i) = c i) :
    Contacts K (whole P Y t) (stamp P Y f) y (fun i => c i.val) := by
  have a := u _ ⟨r.1.mono (union_subset_union_right s),o⟩
  refine w.contacts q a.bound (fun i m l h => ?_)
  by_cases e : i = j
  · subst i
    rw [r.2 _ (mem_union_left _ h),z,zero_mul]
  rw [w.eval m (q.sub i m h) (a.level _ m e),b _ m e]

end NR15.Root.Bay
