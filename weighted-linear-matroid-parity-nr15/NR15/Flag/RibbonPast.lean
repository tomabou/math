import NR15.Flag.RibbonPassage
/-! Concatenate chronological certificates for all inherited
positions, including positions off the current traversal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)


namespace Pale
open TF NR15.Flag.Aux


open Retire Pf.Tag.Setting
variable {B : Finset (Fin m)}
    {d₀ : Ledger F N (Fin m)}
    {i₀ : Fin N}


variable {j : Fin N} {l : ℕ} {d₁ : Ledger F N (Fin m)}

theorem Passage.join (a : Passage y x τ f B t i₀ d₀ l j d₁)
    (b : Passage y x τ f B l j d₁ g i d) : Passage y x τ f B t i₀ d₀ g i d := by
  have u := a.size
  have v := b.size
  have c (r : Fin d₀.n) : d₁.n - d₀.n + r.val < d₁.n := by omega
  refine ⟨u.trans v,Subset.trans a.sub b.sub,?_,?_,?_,?_⟩
  · intro r s e
    exact (a.rate r ⟨_,c r⟩ rfl).trans (b.rate _ s (by simp; omega))
  · intro m a₀
    obtain ⟨w⟩ := b.child (m.mono a.sub) a₀
    exact a.child m w
  · intro m a₀ b₀ r s e k
    obtain ⟨w⟩ := b.child (m.mono a.sub) a₀
    exact b.rank (m.mono a.sub) a₀ w ⟨_,c r⟩ s (by simp;omega)
      (a.rank m w b₀ _ _ rfl k)
  intro m e a₀ b₀
  obtain ⟨w⟩ := b.child (m.mono a.sub) a₀
  have q := card_le_card a.sub
  have r := card_le_card b.sub
  exact (a.cost m (by omega) w b₀).trans (b.cost (m.mono a.sub) (by omega) a₀ w)

theorem Addition.past (a : Addition M x A τ f pay s y g i d₁ d) :
    Passage y x τ f B (g+1) i d₁ g i d := by
  cases a with
  | add u d v w p t =>
    have h := Passage.next (B:=B) u v w p t
    rw [v.main] at h
    exact h

theorem Roll.either (a : Roll M x A τ f pay s y i t d₀ g d) :
    g = t ∧ d = d₀ ∨ Passage y x τ f B t i d₀ g i d := by
  induction a with
  | ready => exact Or.inl ⟨rfl,rfl⟩
  | more v w ih =>
    right
    rcases ih with ⟨e,rfl⟩|u
    · rw [← e]
      exact w.past
    exact u.join w.past

theorem Roll.past (a : Roll M x A τ f pay s y i t d₀ g d) (b : g < t) :
    Passage y x τ f B t i d₀ g i d :=
  a.either.resolve_left (fun h => b.ne h.1)

end Pale
end NR15.Flag.Ordered

