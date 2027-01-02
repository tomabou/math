import NR15.Flag.StrokeClock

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

open NR53.Branched.Restart
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin n)} {a : Reprice.Task (Ordinary.Name p S₀) n}
    {x : Depot F} {s : S ⊆ S₀} {d₁ d₂ : ↥S₀} {m : Fin n}
    {b : Mem ℕ} {live : Mem Bool} {C : Finset (Fin n)}

open NR53.Branched.Rescan.Period.Bound

open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
variable {U' H' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' H'}
    {P' : H' → FamilyOut F (Fin n)}
    {c : Upper (Fin n)} {ρ : Fin n → Fin n} {π τ σ η : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)}
    {E A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {δ : ℤ}

def Rates (a : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀) (x : Depot F) (L : Prices r h) :=
  ∀ i : ↥S, price a s x i = -(2*L.price i.val)

theorem Exact.pair
    (v : Mounted a s x R P) (y : sign S live)
    (e : Exact A w J a s (increase x r live b) t R P)
    (l : Rates a s x L) (d : i₀ ≠ j₀) :
    shifted (ask a s x R P) (uplift S b) i₀ j₀ (2*t) ↔
      shifted (endCost A w J S L) (uplift S b) i₀ j₀ (2*t) := by
  let T₀ := S \ {i₀.val,j₀.val}
  have ne : i₀.val ≠ j₀.val := fun u => d (Subtype.ext u)
  have eq : S \ T₀ = {i₀.val,j₀.val} := by
    have g := i₀.property
    have h := j₀.property
    ext u
    simp [T₀]
  have n : unit a s i₀ ≠ unit a s j₀ := fun u => d (unit_inj' a s u)
  have h := e T₀ sdiff_subset
  rw [cut_pair eq] at h
  have u : due (increase x r live b) t {unit a s i₀,unit a s j₀} =
      2*t-2*((uplift S b i₀:ℤ)+uplift S b j₀) - (price a s x i₀ + price a s x j₀) := by
    rw [due,sum_pair n]
    change -(price a s (increase x r live b) i₀ - (t:ℤ) +
      (price a s (increase x r live b) j₀ - (t:ℤ))) = _
    rw [v.change y,v.change y,uplift,uplift]
    omega
  rw [u] at h
  rw [shifted,ask,h,shifted,endCost]
  have pair {K} : 2*cost w K = 2*cost w J +
      (2*t-2*((uplift S b i₀:ℤ)+uplift S b j₀) - (price a s x i₀ + price a s x j₀)) ↔
      2*(t:ℤ)-2*((uplift S b i₀:ℤ)+uplift S b j₀) = 2*slack w L J S K T₀ := by
    rw [slack_formula (show T₀ ⊆ S from sdiff_subset),eq,l,l]
    simp only [cost,sum_pair ne]
    omega
  constructor
  · rintro ⟨K,c,g⟩
    exact ⟨K,T₀,⟨c,sdiff_subset,by simp [eq,ne]⟩,eq,pair.mp g⟩
  rintro ⟨K,T,c,j,g⟩
  have a : T = T₀ := by
    unfold T₀
    rw [← j]
    ext i
    have u : i ∈ T → i ∈ S := fun b => c.2.1 b
    simp only [mem_sdiff]
    tauto
  subst T
  exact ⟨K,c.1,pair.mpr g⟩

/-- At each instant that can be reached without an earlier gate contact
only tests at equality have to be physically interpreted. -/
def Sound (A : Mat F r p) (w : Fin p → ℤ) (J : Selection p)
    (a : Reprice.Task (Ordinary.Name p S₀) n) (s : S ⊆ S₀)
    (x : Depot F) (R : Hubs D H) (P : H → FamilyOut F (Fin n))
    (live : Mem Bool) (M : ℕ) :=
  ∀ b t, t ≤ M →
    Portals R (partialStart (increase x r live b) t)
      (refresh a R P (increase x r live b)) (dummyRow a) (mate a) →
    Exact A w J a s (increase x r live b) t R P

theorem Mounted.first (v : Mounted a s x R P) (y : sign S live) (l : Rates a s x L)
    (g : Feasible A w L J S) (w₀ : Sound A w J a s x R P live M) :
    First (ask a s x R P) (endCost A w J S L) M := by
  refine ⟨fun _ _ _ _ e => swap e,fun _ _ d _ f => v.floor d f,
    fun _ _ _ _ e => even_end g e,?_⟩
  intro u t p z i j d
  obtain ⟨b,rfl⟩ := extend u
  exact (w₀ b t p (v.prepared y z)).pair v y l d

end NR15.Flag.Stroke
