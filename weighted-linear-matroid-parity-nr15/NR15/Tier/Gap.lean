import NR15.Tier.BatchCost
import NR15.Tier.Nearest

/-! From a support metric to the actual length used by the batch. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Compare
open NR53 Finset

def gaps (a : Grid Bool) (b i j : ℕ) :=
  (range (b*b)).filter (fun k => a i k ≠ a j k)

theorem gap_card (a : Grid Bool) (b i j : ℕ) :
    (gaps a b i j).card = dist a b i j := by
  have h (k) : item a i j k = if a i k ≠ a j k then 1 else 0 := by simp [item,ite_not]
  simp only [dist,h,← sum_filter,gaps,sum_const,smul_eq_mul,mul_one]

variable {I : Type} [DecidableEq I] {n b : ℕ} {a : Grid Bool}
  {s : Fin n → Finset I} {K : Finset I}

structure Words (a : Grid Bool) (b : ℕ) (s : Fin n → Finset I) (K : Finset I) : Prop where
  exact : ∀ i j : Fin n, dist a b i.val j.val = Incidence.distance K (s i) (s j)

theorem Words.short (h : Words a b s K) :
    Incidence.Short K s (fun i => near a b i.val) := by
  constructor
  · intro i
    by_cases p : 0 < i.val
    · have r : 0 < n := p.trans i.isLt
      apply (near_le _ _ _ p).trans
      rw [h.exact i ⟨0,r⟩]
      exact card_le_card (filter_subset _ _)
    · simp [near,p]
  · intro i j p
    rw [← h.exact]
    exact near_le _ _ _ p

def allowance (n d H : ℕ) := 2*((Nat.log 2 d + 1)*(2*(4*(d*H)+d))+n)

theorem Words.length_le (h : Words a b s K)
    {S : Set (Finset I)} {E : Incidence.Wires I} {H : ℕ}
    (conn : Incidence.Connects E S) (inc : ∀ i, s i ∈ S)
    (price : Incidence.length K E ≤ K.card * H) :
    length a b n ≤ allowance n K.card H := by
  have u := h.short.total conn inc
  have e : ∑ i : Fin n, near a b i.val = ∑ i ∈ range n, near a b i :=
    Fin.sum_univ_eq_sum_range (near a b) n
  rw [e] at u
  unfold length allowance
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (u.trans (by gcongr)) _)

theorem Words.of_map (a : Grid Bool) (b : ℕ) (s : Fin n → Finset I) (K : Finset I)
    (e : ℕ → I) (fit : K.card ≤ b*b)
    (map : ∀ k < K.card, e k ∈ K)
    (onto : ∀ j ∈ K, ∃ k < K.card, e k = j)
    (inj : ∀ k < K.card, ∀ l < K.card, e k = e l → k = l)
    (bit : ∀ i : Fin n, ∀ k < K.card, a i.val k = Incidence.bits (s i) (e k))
    (pad : ∀ i : Fin n, ∀ k, K.card ≤ k → k < b*b → a i.val k = false) :
    Words a b s K := by
  constructor
  intro i j
  rw [← gap_card]
  have small {k} (t : k ∈ gaps a b i.val j.val) : k < K.card := by
    obtain ⟨p,r⟩ := mem_filter.mp t
    by_contra! u
    exact r ((pad i k u (mem_range.mp p)).trans (pad j k u (mem_range.mp p)).symm)
  have f : Set.InjOn e ↑(gaps a b i.val j.val) :=
    fun _ p _ q => inj _ (small p) _ (small q)
  rw [← card_image_of_injOn f]
  apply congrArg Finset.card
  ext z
  simp only [Incidence.diff,mem_image,mem_filter]
  constructor
  · rintro ⟨k,p,rfl⟩
    have u := small p
    refine ⟨map _ u,?_⟩
    rw [← bit i _ u,← bit j _ u]
    exact (mem_filter.mp p).2
  · rintro ⟨p,q⟩
    obtain ⟨k,t,rfl⟩ := onto z p
    rw [← bit i _ t,← bit j _ t] at q
    exact ⟨k,mem_filter.mpr ⟨mem_range.mpr (t.trans_le fit),q⟩,rfl⟩

end NR15.Tier.Compare
