import Rank2.Forest.Memory

/-!
# Accounting for contraction, including unrequested losses
Each old tree going into a nontrivial merge is charged, whether or
not its exterior record was chosen as an edge. We also account for
all newly excluded candidates, including failed line checks that
were not requested by a search.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Charge
open Internal
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {m p : ℕ}

theorem nontrivial_bound {f : I → J} (hf : Function.Surjective f)
    (e : I → Bool) (he : ∀ i, (∀ k, f k = f i → k = i) → e i = false) :
    number e ≤ 2*(Fintype.card I - Fintype.card J) := by
  have h (j : J) : 2 + (∑ i ∈ Finset.univ.filter (fun i => f i = j), unit (e i)) ≤
      ∑ _i ∈ Finset.univ.filter (fun i => f i = j), 2 := by
    let s := Finset.univ.filter fun i => f i = j
    obtain ⟨i,hi⟩ := hf j
    have hm : i ∈ s := by simp [s,hi]
    by_cases h : ∀ k, f k = f i → k = i
    · have hs : s = {i} := by ext k; simp [s,← hi]; exact ⟨h k,fun e => e ▸ rfl⟩
      change 2 + ∑ i ∈ s, _ ≤ ∑ _i ∈ s, _
      rw [hs,Finset.sum_singleton,Finset.sum_singleton,he i h]
      decide
    push Not at h
    obtain ⟨k,hk,hn⟩ := h
    have hc : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨k,by simp [s,hk,hi],i,hm,hn⟩
    have hu := Finset.sum_le_sum (s := s) (fun i _ => unit_le (e i))
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hu ⊢
    change 2 + (∑ i ∈ s, _) ≤ s.card*2
    change (∑ i ∈ s, unit (e i)) ≤ s.card at hu
    omega
  have ha := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [Finset.sum_add_distrib,Finset.sum_fiberwise _ f (fun i => unit (e i)),Finset.sum_fiberwise _ f (fun _ => (2:ℕ)),sum_unit] at ha
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  change Fintype.card J * 2 + number e ≤ Fintype.card I * 2 at ha
  omega

variable {Y Z : Memory m p} {f : Y.nodes → Z.nodes}

def growing (f : Y.nodes → Z.nodes) (i : Y.nodes) : Bool :=
  decide (Y.forest.set i ≠ Z.forest.set (f i))

def added (Y Z : Memory m p) := Fintype.card (Added Y.forest.active Z.forest.active)

def merged (Y Z : Memory m p) :=
  Fintype.card Y.nodes + added Y Z - Fintype.card Z.nodes

theorem growth_bound (h : Carries Y.forest Z.forest f) :
    number (growing f) ≤ 2 * merged Y Z := by
  let e : Y.nodes ⊕ Added Y.forest.active Z.forest.active → Bool :=
    Sum.elim (growing f) (fun _ => false)
  have hh := nontrivial_bound h.onto e (by
    rintro (i|a) he
    · simp [e,growing,h.single he]
    · rfl)
  rw [Fintype.card_sum,←sum_unit,Fintype.sum_sum_type] at hh
  rw [←sum_unit]
  exact Nat.le_trans (Nat.le_add_right _ _) hh

def lost (f : Y.nodes → Z.nodes) (i : Y.nodes) : Bool :=
  Y.forest.selected i && !Z.forest.selected (f i)

def charged (f : Y.nodes → Z.nodes) (jobs : Y.nodes → Bool) (i : Y.nodes) :=
  jobs i || lost f i

theorem num_mono {u v : I → Bool} (hu : ∀ i, u i = true → v i = true) :
    number u ≤ number v :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun i _ => hu i)

theorem charge_all {jobs internal : Y.nodes → Bool}
    (h : Carries Y.forest Z.forest f)
    (hj : ∀ i, jobs i = true → Y.forest.selected i = true)
    (hk : ∀ i, Y.forest.set i = Z.forest.set (f i) → Z.forest.selected (f i) = true →
      Y.forest.selected i = true ∧ jobs i = false)
    (hl : count Y.frozen + mass Y.forest internal ≤ count Z.frozen) :
    Transition (Y.cover.counts Y.frozen) (Z.cover.counts Z.frozen)
      (added Y Z) (merged Y Z) (number (charged f jobs)) (mass Y.forest internal) := by
  apply h.progress _ _ _ hl
  · intro i hi
    simp only [charged,lost,Bool.or_eq_true,Bool.and_eq_true] at hi
    rcases hi with hj'|he
    · exact hj i hj'
    · exact he.1
  · intro i hi hs
    obtain ⟨h₁,h₂⟩ := hk _ hi hs
    exact ⟨h₁,by simp [charged,h₂,lost,hs]⟩

end Rank2.Forest.Charge
