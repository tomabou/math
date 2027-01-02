import NR15.Flag.StrokeFirst

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Stroke
open Finset NR53 NR53.Branched NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Front
open scoped Classical
variable {I : Type} {M t k : ℕ} {X Y : I → I → ℤ → Prop}
    {u : I → ℕ} {i j : I} {q : ℤ}

variable {F : Type} [Field F] [DecidableEq F] {r p n h h' : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {L' : Prices r h'}
    {X₀ : ↥S → ↥S → ℤ → Prop} {z : ↥S → ℕ}
    {i₀ j₀ : ↥S} {M₀ : ℕ} {y : ↥S → Bool × ℤ}

def endCost (A : Mat F r p) (w : Fin p → ℤ) (J : Selection p) (S : Selection r)
    (L : Prices r h) (i j : ↥S) (q : ℤ) : Prop :=
  ∃ K T, Augment A J S K T ∧ S \ T = {i.val,j.val} ∧ q = 2*slack w L J S K T

def height (X : I → I → ℤ → Prop) (i : I) (q : ℤ) :=
  ∃ j, i ≠ j ∧ X i j q

def charges (S : Selection r) (L : Prices r h) (L' : Prices r h') (z : ↥S → ℕ) (t : ℕ) :=
  ∀ i : ↥S, L.price i.val - (z i:ℤ) = L'.price i.val - (t:ℤ)

theorem shift (c : charges S L L' z M₀) (d : i₀ ≠ j₀) :
    shifted (endCost A w J S L) z i₀ j₀ q ↔
    ∃ K T, Augment A J S K T ∧ S \ T = {i₀.val,j₀.val} ∧
      q = 2*slack w L' J S K T + 4*M₀ := by
  unfold shifted endCost
  refine exists_congr fun K => exists_congr fun T =>
    and_congr_right fun a => and_congr_right fun e => ?_
  have i := c i₀
  have j := c j₀
  have ne : i₀.val ≠ j₀.val := fun t => d (Subtype.ext t)
  rw [slack_formula a.2.1,slack_formula a.2.1,e]
  simp only [cost,sum_pair ne]
  omega

theorem shifted_end (c : charges S L L' z M₀) :
    height (shifted (endCost A w J S L) z) i₀ q ↔
    ∃ K T, Augment A J S K T ∧ i₀.val ∈ S \ T ∧
      q = 2*slack w L' J S K T + 4*M₀ := by
  constructor
  · rintro ⟨j,d,h⟩
    obtain ⟨K,T,b,e,g⟩ := (shift c d).mp h
    exact ⟨K,T,b,by simp [e],g⟩
  rintro ⟨K,T,b,v,g⟩
  obtain ⟨j,d,e⟩ := Branched.partner b.2.2 v
  exact ⟨j,d,(shift c d).mpr ⟨K,T,b,e,g⟩⟩

theorem even_end (a : Feasible A w L J S)
    (e : endCost A w J S L i₀ j₀ q) : 0 ≤ q ∧ q % 2 = 0 := by
  obtain ⟨K,T,b,_,rfl⟩ := e
  have h := (L.nonneg S T).trans (a.lower K T b.2.1 b.1)
  omega

theorem clean_end (a : Feasible A w L' J S) (c : charges S L L' z M₀) :
    clean (endCost A w J S L) z (2*M₀) := by
  intro i j d q h
  obtain ⟨K,T,b,_,rfl⟩ := (shift c d).mp h
  have h := (L'.nonneg S T).trans (a.lower K T b.2.1 b.1)
  omega

theorem First.bounds (b : First X₀ (endCost A w J S L) M)
    (c : charges S L L' z M₀) (g : 2*M₀ ≤ M)
    (u : ∀ i, CutResult (height (shifted X₀ z) i) (4*M₀) (y i)) :
    Bounds A w L' J S (fun i => quoteAt M₀ (y i) - 4*(M₀:ℤ)) := by
  intro i l hl
  change l ≤ quoteAt M₀ (y i) - 4*(M₀:ℤ) ↔ _
  constructor
  · intro e K T t d
    by_contra! h
    let w₀ := 2*slack w L' J S K T + 4*(M₀:ℤ)
    have r : w₀ ≤ (4*M₀:ℕ) := by unfold w₀;omega
    obtain ⟨j,v,f⟩ := (shifted_end c (i₀:=i)).mpr ⟨K,T,t,d,(rfl : w₀ = _)⟩
    obtain ⟨x,a,s⟩ := b.retreat v (by omega) f
    have m := (u i).1.mpr ⟨x,⟨j,v,s⟩,a.trans r⟩
    have q := ((u i).2 m).1.2 x ⟨j,v,s⟩
    rw [quoteAt,ite_eq_left m] at e
    unfold w₀ at a
    omega
  intro w₀
  rw [quoteAt]
  split
  next m =>
    obtain ⟨⟨⟨j,d,e⟩,_⟩,q⟩ := (u i).2 m
    obtain ⟨x,a,s⟩ := b.advance d (by omega) e
    obtain ⟨K,T,t,r,f⟩ := (shifted_end c).mp ⟨j,d,s⟩
    have h := w₀ K T t r
    omega
  omega

end NR15.Flag.Stroke
