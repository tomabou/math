import NR15.Root.BayRegular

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


structure Quiet (K : Matrix I I F) (P : Finset ℕ) (D : ℕ → Finset I)
    (f : ℕ → I → F) (t : Bool → I) (y : I → F) : Prop where
  bound : ∀ α, (K *ᵥ y) (t α) = 0
  level : ∀ i ∈ P, ∀ x, Unseen (D i) (f i) x → Hollow.link K x y = 0

include w q

theorem Plan.clear (z : Quiet K P D f t y) :
    Clear K (whole P Y t) (stamp P Y f) y := by
  intro x h e
  have r := w.rooms q
  have a : Hollow.link K x y = 0 := by
    rw [r.expand h e,Hollow.link,sum_dotProduct]
    apply sum_eq_zero
    rintro (j|α) _
    · have m := (mem_inter.mp j.property).1
      exact z.level _ m _ ⟨(trim_on _ _).mono (q.sub _ m),r.each _ h e (.inl j)⟩
    exact against (trim_on _ _) (z.bound _)
  rw [Hollow.link,w.alt.skew,← Hollow.link,a,neg_zero]

theorem Plan.read (z : Quiet K P D f t y) (b : ∀ k ∈ P, (K *ᵥ y) (p k) = c k) :
    Contacts K (whole P Y t) (stamp P Y f) y (fun j => c j.val) := by
  refine w.contacts q z.bound ?_
  intro i h l m
  rw [w.eval h (q.sub _ h m) (z.level _ h),b i h]

theorem Plan.updated (z : Quiet K P D f t y) (b : ∀ k ∈ P, (K *ᵥ y) (p k) = c k)
    (a : Shift K (whole P Y t) B S x g) (s : On S y)
    (e : ∀ j : ↥P, d j.val = -Hollow.mark (stamp P Y f) g j)
    (r : Hollow.link K x y = c i) : Hollow.link B x y = act P i d c :=
  Hollow.update a (w.read q z b) s e r

theorem Plan.zero (z : Quiet K P D f t y) (b : ∀ k ∈ P, (K *ᵥ y) (p k) = c k)
    (a : Shift K (whole P Y t) B S x g) (s : On S y)
    (e : ∀ j : ↥P, d j.val = -Hollow.mark (stamp P Y f) g j)
    (r : Hollow.link K x y = Hollow.link B x y) (k : c i = 0) : act P i d c = 0 :=
  zero_update a (w.read q z b) s e r k

end NR15.Root.Bay
