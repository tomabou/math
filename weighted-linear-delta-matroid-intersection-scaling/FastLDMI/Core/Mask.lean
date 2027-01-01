import FastLDMI.Core.Cofactors
import Mathlib.Data.Finset.Powerset

/-!
# Noncancelling decomposition of a paired principal minor

We take an inclusion-exclusion sum of masked Pfaffians. After expanding
a row the same linear functional with restricted coefficients acts on
smaller Pfaffians. Consequently a nonzero result needs a matching on
which the functional is nonzero. Every matching with more than two
terminals admits a proper pair-closed cut. Toggling it cancels the
sum, so one of the nonempty masks must have been regular.
-/
open Finset LDMI
open scoped symmDiff

namespace FastLDMI.Pf

noncomputable section
open scoped Classical

abbrev Cuts (V : Type) := Finset (Finset V)

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A : Mat V K} {s t : Finset V} {p : V → V}

/-- A contact is retained exactly when it crosses none of the cuts. -/
def same (q : Cuts V) (x y : V) : Prop := ∀ c ∈ q, x ∈ c ↔ y ∈ c

def masked (A : Mat V K) (q : Cuts V) : Mat V K :=
  fun i j => if same q i j then A i j else 0

omit [Fintype V] [DecidableEq V] in
theorem mask_alt (a : Alt A) (q : Cuts V) : Alt (masked A q) := by
  constructor
  · intro x; simp [masked,a.diag]
  · intro x y
    have h : same q x y ↔ same q y x :=
      ⟨fun h c hc => (h c hc).symm, fun h c hc => (h c hc).symm⟩
    simp only [masked,h,a.skew x y]
    split <;> simp

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mask_empty (A : Mat V K) : masked A ∅ = A := by
  funext i j
  simp [masked,same]

def compatible (q : Cuts V) (m : V → V) (s : Finset V) :=
  ∀ i ∈ s, same q i (m i)

omit [Fintype V] in
theorem compatible_link {x y : V} (hx : x ∉ s) (hy : y ∉ s)
    (q : Cuts V) (m : V → V) :
    compatible q (link x y m) (insert x (insert y s)) ↔
      same q x y ∧ compatible q m s := by
  constructor
  · intro h
    refine ⟨by simpa using h x (by simp), ?_⟩
    intro i hi
    simpa only [link_off hx hy hi] using h i (by simp [hi])
  · rintro ⟨h,hm⟩ i hi
    simp only [mem_insert] at hi
    rcases hi with rfl|rfl|hi
    · simpa using h
    · rw [link_r]; exact fun c hc => (h c hc).symm
    · rw [link_off hx hy hi]; exact hm i hi

theorem expand_mask (a : Alt A) (q : Cuts V) {x : V} (hx : x ∈ s) :
    pf (masked A q) s =
      ∑ y ∈ s.erase x, (if same q x y then
        A x y * (sign K s x * sign K (s.erase x) y) else 0) *
        pf (masked A q) ((s.erase x).erase y) := by
  rw [expand (mask_alt a q) hx, row]
  refine Eq.trans (sum_subset (f := fun y =>
      masked A q x y * del x (del y (pf (masked A q))) s)
      (subset_univ (s.erase x)) ?_).symm ?_
  · intro y _ hy; simp [del,hx,hy]
  · refine sum_congr rfl fun y hy => ?_
    by_cases h : same q x y <;> simp [del,masked,h,hx,hy,mul_assoc]

/-- Linear test on masked Pfaffians. -/
theorem witness (a : Alt A) (qs : Finset (Cuts V)) (u : Cuts V → K)
    (h : ∑ q ∈ qs, u q * pf (masked A q) s ≠ 0) :
    ∃ m, Paired m s ∧ (∑ q ∈ qs, if compatible q m s then u q else 0) ≠ 0 := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx⟩ := hs
      simp only [expand_mask a _ hx, mul_sum, ← mul_assoc] at h
      rw [sum_comm] at h
      obtain ⟨y,hy,hn⟩ := exists_ne_zero_of_sum_ne_zero h
      let t := (s.erase x).erase y
      let c := A x y * sign K s x * sign K (s.erase x) y
      let v := fun q => u q * (if same q x y then c else 0)
      have hne : y ≠ x := (mem_erase.mp hy).1
      have ex : x ∉ t := by simp [t]
      have ey : y ∉ t := by simp [t]
      have ed : t ⊂ s := Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset hx)
      obtain ⟨m,hm,he⟩ := ih t ed v hn
      have eq : insert x (insert y t) = s := by ext; unfold t; grind
      refine ⟨link x y m, eq ▸ hm.link ex ey hne.symm, ?_⟩
      rw [← eq]
      intro hz
      apply he
      refine Eq.trans ?_ (show (∑ q ∈ qs, if compatible q (link x y m)
        (insert x (insert y t)) then u q else 0) * c = 0 from by rw [hz,zero_mul])
      rw [sum_mul]
      refine sum_congr rfl fun q _ => ?_
      rw [compatible_link ex ey]
      by_cases b : same q x y <;> by_cases d : compatible q m t <;> simp [b,d,v]
    · rw [not_nonempty_iff_eq_empty.mp hs] at h ⊢
      exact ⟨id,Paired.empty id,by simpa [compatible] using h⟩

def coeff (K : Type) [Field K] (q : Cuts V) : K := (-1 : K)^q.card

omit [Fintype V] in
private theorem coeff_switch (q : Cuts V) (c : Finset V) :
    coeff K q + coeff K (q ∆ {c}) = 0 := by
  by_cases hc : c ∈ q
  · have e : q ∆ {c} = q.erase c := by ext; grind
    have h := card_erase_add_one hc
    unfold coeff
    rw [e]
    conv_lhs => lhs; rw [← h,pow_succ]
    simp
  · have e : q ∆ {c} = insert c q := by ext; grind
    simp [coeff,e,hc,pow_succ]

omit [Fintype V] in
theorem zero_matching (U : Cuts V) {m : V → V}
    {c : Finset V} (hc : c ∈ U) (cut : ∀ i ∈ s, i ∈ c ↔ m i ∈ c) :
    (∑ q ∈ U.powerset, if compatible q m s then coeff K q else 0) = 0 := by
  refine sum_involution (fun q _ => q ∆ {c}) ?_ ?_ ?_ ?_
  · intro q _
    have e : compatible (q ∆ {c}) m s ↔ compatible q m s := by
      unfold compatible same
      constructor
      · intro h i hi w hw
        by_cases he : w = c
        · subst w; exact cut i hi
        · exact h i hi w (by grind)
      · intro h i hi w hw
        by_cases he : w = c
        · subst w; exact cut i hi
        · exact h i hi w (by grind)
    simp only [e]
    split
    · exact coeff_switch _ _
    · simp
  · intro q _ _ e
    change q ∆ {c} = q at e
    have : c ∈ q ∆ {c} ↔ c ∈ q := by rw [e]
    grind
  · intro q hq
    rw [mem_powerset] at hq ⊢
    grind
  · intro q _; ext; grind

end
end FastLDMI.Pf
