import FastLDMI.Numeric.Entry.Initial

/-!
# The new chart at a refinement step

All branch and dummy terminal prices, and both physical prices of each
optional pair, meet the parity and contact conditions needed to start
a fresh price forest. The entry potential is exactly twice the previous
marked cost. The algorithm uses only the incoming fee array.
-/

open Finset LDMI Sum

namespace FastLDMI.Numeric.Entry

open Scaling

variable {T V I K : Type} {p : Axes T I → ℤ} {a : I → V} {R : Tree T V}
    {c : I → ℤ} {B : Finset I}

def old : Packed T I → Axes T I
  | inl x => x
  | inr i => inr i

theorem location (R : Tree T V) (a : I → V) (x : Packed T I) :
    (R.append a).place a x = R.place a (old x) := by
  rcases x with _|(_|_) <;> rfl

variable [DecidableEq I]

theorem restored_parity (even : ∀ i, pairSum p i % 2 = 0)
    (fees : ∀ i, c i % 2 = 0) (B : Finset I) (x : Packed T I) :
    restored B p c x % 2 = p (old x) % 2 := by
  have right (i : I) : restored B p c (inr (inr i)) % 2 = p (inr (inr i)) % 2 := by
    by_cases h : i ∈ B <;> simp [restored,transferPrice,storagePrice,locate,increment,h]
  rcases x with x|(i|i)
  · have eq := mandatory_parity even B c x
    unfold terminalSum at eq
    rw [old]
    omega
  · have eq := congrFun (restored_sum B p c) i
    have e := even i
    have f := fees i
    have g := right i
    unfold pairSum at eq e
    rw [old]
    omega
  · exact right i

variable [Fintype T] [Fintype I]

theorem restored_aligned (parity : (R.append a).Aligned univ p)
    (fees : ∀ i, c i % 2 = 0) (B : Finset I) :
    ((R.append a).append a).Aligned univ (restored B p c) := by
  have even (i : I) : pairSum p i % 2 = 0 :=
    parity.same (i:=inr (inl i)) (j:=inr (inr i)) (mem_univ _) (mem_univ _) rfl
  intro x _ y _
  have e := restored_parity even fees B x
  have f := restored_parity even fees B y
  have g := parity (old x) (mem_univ _) (old y) (mem_univ _)
  change (restored B p c x + restored B p c y -
    (R.metric ((R.append a).place a x) ((R.append a).place a y) : ℤ)) % 2 = 0
  rw [location,location]
  change (p (old x) + p (old y) - (R.metric (R.place a (old x)) (R.place a (old y)) : ℤ)) % 2 = 0 at g
  omega

namespace Canopy

variable [DecidableEq V] [Field K] {P : Canopy V I K} {w : I → ℤ}
    {F : Finset I → Prop}

def restore (P : Canopy V I K) (B : Finset I) (c : I → ℤ) :
    Initial (Axes (V ⊕ V) I) V I K :=
  ⟨P.tree.append P.site,P.site,orient P.expanded B,restored B P.prices c⟩

variable [Fintype V]

theorem ExitTable.restored (h : P.ExitTable B w F)
    (increase : ∀ i, w i ≤ c i) (fees : ∀ i, c i % 2 = 0) :
    (P.restore B c).Cert F c (total w B) := by
  have r := h.realized
  refine ⟨r.family,oriented r.alt B,r.tree.append r.pos,r.pos,r.odd.append P.site,
    restored_aligned r.parity fees B,r.safe.restored r.signs increase,restored_sum _ _ _,?_⟩
  have eq := r.potential c c 0
  dsimp only at eq
  rw [initialPotential] at eq
  exact eq.symm.le

def twice (b z : I → ℤ) := fun i => 2 * price (b i) (z i)

omit [DecidableEq I] [Fintype I] in
theorem twice_total (b z : I → ℤ) (s : Finset I) :
    total (twice b z) s = 2 * total (marked b z) s := by
  simp only [twice,total,marked,mul_sum]

theorem ExitTable.digit {b b' z : I → ℤ} {J : ℕ}
    (h : P.ExitTable B (twice b z) F)
    (marks : ∀ i, BoundedMark J (z i))
    (step : ∀ i, b' i = 2 * b i ∨ b' i = 2 * b i + 1) :
    let c := marked b' (fun _ => base J)
    (P.restore B c).Cert F c (2 * total (marked b z) B) := by
  rw [← twice_total]
  refine h.restored ?_ ?_
  · intro i
    exact sub_nonneg.mp (switch_bound (marks i) (step i)).1
  · intro i
    unfold marked price
    omega

end Canopy
end FastLDMI.Numeric.Entry
