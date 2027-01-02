import NR15.Root.HighFilter
import NR15.Root.HighLit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glow
open NR53.Phys NR53.Skew NR53.Front NR53.Wedge
variable {F U H : Type} [Field F] [DecidableEq F] {n p r e v : ℕ} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {d : Gap (Fin n)}
  {z : Depot F} {s : Search.Labels} {a : Mem ℕ}
  {L : Prices r e} {A : Mat F r p} {w : Fin p → ℤ} {B : Selection p} {S : Selection r}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {G : Locations r e v} {u : Fin v → ℕ}
  {live : Mem Bool} {strength names : Mem ℕ}


open NR15.Mouth
variable {K : Type} {α : Halo (Fin n) K} {M : ℕ} {q : Fin n → ℤ} {p₀ : Scale}

def zone (s : Search.Labels) (t : Fin n → K) (k : K) :=
  {i : Fin n | 0 < Lines.score s i ∧ t i = k}

def volumes (p : Scale) (s : Search.Labels) (t : Fin n → K) (k : K) := Mouth.mass p (zone s t k)

theorem compact [Fintype K] (p : Scale) (s : Search.Labels) (t : Fin n → K) :
    ∑ k, volumes p s t k ≤ Mouth.mass p (Set.univ : Set (Fin n)) := by
  have h (k : K) : volumes p s t k =
      ∑ i, if 0 < Lines.score s i ∧ t i = k then Mouth.value p i.val else 0 := by
    rw [←sum_filter]
    have e : (zone s t k).toFinset = univ.filter (fun i => 0 < Lines.score s i ∧ t i = k) := by ext i;rw [Set.mem_toFinset,mem_filter,and_iff_right (mem_univ _)];rfl
    rw [volumes,Mouth.mass,e]
  simp_rw [h]
  rw [sum_comm,← Balance.total_flag]
  simp only [Balance.total,Balance.val,Balance.flag,Set.mem_univ,ite_true,mul_one]
  refine sum_le_sum fun i _ => ?_
  by_cases e : 0 < Lines.score s i <;> simp [e]

theorem pair_le (j k : Fin n) (t : 2*(p₀.1.1+2*p₀.1.2) ≤ p₀.2.2) :
    Mouth.mass p₀ ({j,k} : Set (Fin n)) ≤ p₀.2.2 := by
  have m (j : Fin n) : Mouth.value p₀ j.val ≤ p₀.1.1+2*p₀.1.2 := by unfold Mouth.value;split <;> omega
  by_cases eq : j = k
  · subst j;simp [Mouth.mass];have := m k;omega
  simp [Mouth.mass,eq]
  have := m j;have := m k;omega

theorem restricted (c : Chart A w B S L z R P f m g)
    (l : Dim α R q M) (t : 2*(p₀.1.1+2*p₀.1.2) ≤ p₀.2.2)
    (u : ∀ i, 0 < α.level i → Mouth.mass p₀ (α.area (α.site i)) ≤ p₀.2.2)
    (i : Fin n) (a : 0 < (l.boost f).level i) :
    Mouth.mass p₀ ((l.boost f).area ((l.boost f).site i)) ≤ p₀.2.2 := by
  by_cases b : 0 < α.level i
  · apply le_trans _ (u i b)
    apply monotone
    rintro j ⟨_,h⟩
    change α.newTag R.ofAxis j = α.newTag R.ofAxis i at h
    by_cases hj : 0 < α.level j <;> simp [Halo.newTag,hj,b] at h
    exact ⟨hj,h⟩
  have hi : f (Wedge.home R i) := by
    change 0 < intensity R f α (2*M) i at a
    unfold intensity at a
    split at a <;> grind
  apply le_trans _ (pair_le (Wedge.home R i) (m (Wedge.home R i)) t)
  apply monotone
  rintro j ⟨_,h⟩
  change α.newTag R.ofAxis j = α.newTag R.ofAxis i at h
  by_cases hj : 0 < α.level j <;> simp [Halo.newTag,hj,b] at h
  rcases R.cover j with e|⟨k,rfl⟩
  · left;exact e.trans (congrArg R.hub h)
  right
  exact (c.aux.single _ hi).only k (h.trans (R.own _).symm)

end Glow
end NR15.Root.High
