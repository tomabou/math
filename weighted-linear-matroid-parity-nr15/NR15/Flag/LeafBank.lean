import NR15.Flag.LeafPivot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex.Mass.Leaf
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g f e : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}

def balance (n m : ℕ) (p : Mem ℕ) (f : Mem Bool) (o : Bool) (i : ℕ) :=
  if o then energy n m p true i else base n m p i + credit n m p f i

def bank (n m : ℕ) (p : Mem ℕ) (g f : Mem Bool) :=
  ∑ i ∈ reps n p, balance n m p f (g i) i

theorem limit (a : Classes n p) (l : m ≤ n) :
    bank n m p g f ≤ 10*m := by
  apply le_trans _ (account_bound (g:=g) a l)
  apply sum_le_sum
  intro i _
  cases g i
  · exact Nat.add_le_add_left cap _
  exact le_rfl

theorem later (v : Later n o₁ o₂) : bank n m p o₂ f ≤ bank n m p o₁ f := by
  apply sum_le_sum
  intro i h
  have r := v i (rep_iff.mp h).1
  unfold balance energy
  split_ifs <;> first | omega | tauto

theorem steady (v : Side n p u g o) :
    (∑ i ∈ kids n p u r, balance n m p f (g i) i) =
      ∑ i ∈ kids n p u r, balance n m p f (g r) i := by
  apply sum_congr rfl
  intro i x
  have l := v.uniform i (kid_iff.mp x).1
  rw [(kid_iff.mp x).2.2] at l
  rw [l]

/-- A flat cold parent survives without opening. -/
def Stop (n : ℕ) (p u : Mem ℕ) (g f e : Mem Bool) :=
  ∀ r ∈ reps n u, g r = false → e r = true →
    f r = true ∧ ∀ i < n, u i = r → p i = r

theorem fixed (a : Crossing n m p u) (b : r ∈ reps n u)
    (keep : ∀ i < n, u i = r → p i = r) :
    levy n m p u r = 0 ∧ kids n p u r = {r} ∧ base n m p r = base n m u r := by
  obtain ⟨x,y⟩ := rep_iff.mp b
  have k : Large n p r ↔ Large n u r := by
    have d : group n p r = group n u r := by
      ext j
      rw [member,member,y,keep _ x y]
      exact and_congr_right fun h => ⟨fun v => by rw [← a.refines j h,v,y],keep _ h⟩
    rw [Large,Large,d]
  have q : ∀ i < m, u i = r → p i = r := fun i v => keep _ (v.trans_le a.size)
  refine ⟨ite_eq_right (fun f => f.2 ⟨keep _ x y,k.mpr f.1,q⟩),?_,?_⟩
  · ext i
    rw [kid_iff,mem_singleton]
    constructor
    · rintro ⟨h,e,z⟩;exact e.symm.trans (keep _ h z)
    rintro rfl
    exact ⟨x,keep _ x y,y⟩
  rw [base,base,(a.refines.row_eq a.size y).mpr q]

theorem rise (a : Nested n m p u) (y : Wooded n m u) (v : Side n p u g true)
    (l : r ∈ reps n u) :
    balance n m u f (g r) r + levy n m p u r ≤
      ∑ i ∈ kids n p u r, balance n m p f (g i) i := by
  rw [steady v]
  by_cases h : g r = true
  · have w := a.up y v l
    rw [v.constant,h] at w
    rw [h]
    exact w
  obtain ⟨b,d⟩ := v.fixed_cost a.toCrossing h l
  have k := (fixed a.toCrossing l
    (fun i g => (v.same a.toCrossing h l g).mpr)).2.2
  have q := Bool.eq_false_iff.mpr h
  rw [v.single a.toCrossing h l,sum_singleton,b,add_zero,q]
  rw [q,cold,cold,k] at d
  simp only [balance,credit,k,Nat.add_left_cancel d, Bool.false_eq_true,↓reduceIte,le_refl]

theorem fall (a : Crossing n m p u) (y : Wooded n m u) (v : Side n p u g false)
    (π : Pivot n m p u f) (c : Stop n p u g f e) (l : r ∈ reps n u) :
    (∑ i ∈ kids n p u r, balance n m p f (g i) i) + levy n m p u r ≤
      balance n m u e (g r) r := by
  rw [steady v]
  by_cases h : g r = false
  · rw [h]
    by_cases d : e r = true
    · obtain ⟨q,s⟩ := c r l h d
      obtain ⟨b,j,k⟩ := fixed a l s
      rw [j,sum_singleton,b]
      simp [balance,credit,d,q,k]
    change (∑ i ∈ kids n p u r, (base n m p i + credit n m p f i)) + _ ≤
      base n m u r + credit n m u e r
    have b : credit n m u e r = score n m u r := ite_eq_right d
    rw [sum_add_distrib,joined_rows a.refines a.fine,Nat.add_assoc,b]
    exact Nat.add_le_add_left (gain a π y l) _
  obtain ⟨b,d⟩ := v.fixed_cost a h l
  rw [v.single a h l,sum_singleton,b,Nat.add_zero,Bool.eq_true_of_not_eq_false h]
  rw [Bool.eq_true_of_not_eq_false h] at d
  exact d.le

theorem split (a : Crossing n m p u) (y : Wooded n m u) (v : Side n p u g false)
    (π : Pivot n m p u f) (c : Stop n p u g f e) :
    bank n m p g f + traffic n m p u ≤ bank n m u g e := by
  unfold bank traffic
  rw [← regroup (p:=p) a.coarse,← sum_add_distrib]
  exact sum_le_sum fun _ h => fall a y v π c h

theorem combine (a : Nested n m p u) (y : Wooded n m u) (v : Side n p u g true) :
    bank n m u g f + traffic n m p u ≤ bank n m p g f := by
  unfold bank traffic
  rw [← regroup (p:=p) a.coarse,← sum_add_distrib]
  exact sum_le_sum fun _ h => rise a y v h

end NR53.Held.Online.Flex.Mass.Leaf
