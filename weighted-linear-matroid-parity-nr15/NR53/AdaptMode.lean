import NR53.GainHybrid

/-! Run a complete retry, sharing its designated solution with the initial root. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff
variable {r p h u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {J K E Z : Selection p} {S T : Selection h}
open Ordinary Rack Loom
variable [DecidableEq F]
variable {x : Request F}

section
open Ordinary.Route

theorem paid_reduced (h : 0 < δ) (x : I → Request F) (N : I → ℕ)
    (p : ∀ i, 0 < (x i).1.r) (a : ∀ i, (x i).1.r ≤ (x i).2.1^12)
    (b : ∀ i, spanSize (x i).1.baseInput ≤ N i) :
    Paid F x (fun i => finalTry (x i))
      (fun i => (reduced (x i):ℝ)*rate δ (x i).2.1 (N i)) := by
  let t := fun i => (x i).1
  let u := fun i => (x i).2.1
  let H := fun i => reducedHigh (u i) (t i)
  let M := fun i => reducedMid (u i) (t i)
  have hf := bounds (x:=x) p a b h (v:=H)
    (fun i hi => (pow_pos hi 12).trans_le (high_floor hi (t i)))
  have hm := bounds (x:=x) p a b h (v:=M)
    (fun i hi => (pow_pos hi 12).trans_le (mid_floor hi (t i)))
  have top := paid_hybrid h x N p a b
  have mid : Paid F x (fun i => (t i).middle (t i).r) (fun i => (M i:ℝ)*rate δ (u i) (N i)) := by
    apply Paid.input.fst.seq
    refine run_bent h t u N p a b (unit_charged F h) M
      (fun i hi => mid_floor hi (t i)) 42000 ?_
    intro i
    rw [Nat.cast_ofNat]
    apply both_bounds
    · refine (((unit_charged F h).bent_le (x:=(t i).baseInput) (p i) (t i).start (t i).r).trans
        (bill_mid h (valid _ (t i).sized) (p i) (a i) (b i))).trans ?_
      exact mul_le_mul_of_nonneg_right (by norm_num) (by unfold rate multiplier; positivity)
    exact bill_slot_unit (v:=u i) (N:=N i) h (valid (t i).tray (t i).sized) (p i) (a i) (b i) (t i).s
  have f := Fixed.var (F:=F) (X:=Request F)
  exact pick (p:=fun i => (u i)^8 < (t i).s) hf hm
    ((f.snd.fst.seq (fixed_power 8)).lt f.fst.fst.snd.snd.snd) (fun _ => rfl) top mid

end

/-! Run the W.7 tier algorithm even on a request for an exhaustive answer. Only a possible early exit needs a second ordinary solve. -/
/-- The available unit count is a field of the concrete input loom. -/
def primary (x : Request F) : Request F :=
  if x.2.2.2 then (x.1,x.2.1,x.1.s,false) else x

def candidate (k : ℕ) (x : Request F) := invoke k (primary x)

def lengthAt (k : ℕ) (x : Request F) :=
  Route.delta x.1.baseInput x.1.start (candidate k x)

def redo (k : ℕ) (x : Request F) : Bool :=
  x.2.2.2 && decide (x.2.1^5 ≤ x.1.s) && decide (cut k x ≤ lengthAt k x)

def resolve (k : ℕ) (x : Request F) :=
  if redo k x then finalTry x else candidate k x

def fallback (k : ℕ) (x : Request F) : ℕ :=
  if redo k x then min (second x) (min (whole x.2.1) (reduced x) - fee k (primary x)) else 0

def price (k : ℕ) (x : Request F) :=
  fee k (primary x) + fallback k x

theorem redo_iff :
    redo k x = true ↔ x.2.2.2 = true ∧ x.2.1^5 ≤ x.1.s ∧ cut k x ≤ lengthAt k x := by
  simp [redo,and_assoc]

theorem of_short (b : x.2.2.2 = false) :
    resolve k x = invoke k x ∧ price k x = fee k x := by
  simp [resolve,price,fallback,redo,primary,b,candidate]

theorem main_case (b : x.2.2.2 = true) (p : 0 < x.1.r) :
    x.1.From x.1.r (resolve k x) := by
  unfold resolve
  split
  · exact final_spec p
  next a =>
    have h : x.2.1^5 ≤ x.1.s → ¬ cut k x ≤ lengthAt k x :=
      fun l t => a (redo_iff.mpr ⟨b,l,t⟩)
    by_cases l : x.1.s < x.2.1^5
    · have v : 0 < x.2.1 := Nat.pos_of_ne_zero (fun z => by simp [z] at l)
      have n := Nat.pow_le_pow_right v (by decide : 5 ≤ 8)
      rw [candidate,primary,ite_eq_left b,invoke]
      simp only [Bool.false_eq_true,ite_false,not_lt.mpr (l.le.trans n),l,ite_true]
      exact bottom_spec p
    have v : x.1.From (cut k x) (candidate k x) := by
      rw [candidate,primary,ite_eq_left b,invoke]
      simp only [Bool.false_eq_true,ite_false,l]
      split
      · exact upper_spec p _
      · exact middle_spec p _
    exact ⟨v.valid,v.units,Or.inl (v.goal.resolve_right (h (le_of_not_gt l))),v.gain,v.strict⟩

theorem resolve_ok (k : ℕ) (x : Request F) (p : 0 < x.1.r) :
    x.1.From (if x.2.2.2 then x.1.r else
      if x.2.1^8 < x.2.2.1 then cut k x else
        if x.2.2.1 < x.2.1^5 then x.1.r else cut k x) (resolve k x) := by
  cases b : x.2.2.2
  · rw [(of_short (k:=k) b).1,invoke,b]
    simp only [Bool.false_eq_true,ite_false]
    split
    · exact upper_spec p _
    split
    · exact bottom_spec p
    · exact middle_spec p _
  · exact main_case b p

/-! The tier search and the test are covered even if a repeat is necessary. This accounts for all three branches, including scale one. -/
theorem first_cap {a g : ℕ} (l : 0 < u) (w : 2*g ≤ a) :
    amount u a false g ≤ whole u := by
  simp only [amount,Bool.false_eq_true,ite_false,low,mid,high,whole]
  split
  · exact Nat.pow_le_pow_right l (by decide)
  rename_i z
  split
  · rename_i v
    rw [show u^20 = u^5*u^15 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  rcases (show 1 ≤ u from l).eq_or_lt with e|v
  · subst u
    norm_num at z ⊢
    omega
  have a' : 2*u^14 ≤ u^20 := calc
    _ ≤ u^6*u^14 := Nat.mul_le_mul_right _
      (le_trans (show 2 ≤ u by omega) (Nat.le_self_pow (by decide) _))
    _ = _ := by ring
  have b : 2*(g*u^12) ≤ u^20 := calc
    _ = (2*g)*u^12 := by ring
    _ ≤ u^8*u^12 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  omega

theorem first_spec (b : x.2.2.2 = true) (p : 0 < x.1.r) (k : ℕ) :
    ∃ l, x.1.From l (candidate k x) := by
  unfold candidate primary
  rw [ite_eq_left b,invoke]
  simp only [Bool.false_eq_true,ite_false]
  split
  · exact ⟨_,upper_spec p _⟩
  split
  · exact ⟨_,bottom_spec p⟩
  · exact ⟨_,middle_spec p _⟩

theorem primary_le (h : 0 < x.2.1) (p : 0 < x.1.r) (k : ℕ) (b : x.2.2.2 = true) :
    fee k (primary x) ≤ whole x.2.1 := by
  obtain ⟨l,v⟩ := first_spec b p k
  have w : 2*x.1.profit (candidate k x) ≤ x.1.s :=
    (Nat.le_add_left _ _).trans_eq v.volume
  unfold fee
  change amount _ _ _ ((primary x).1.profit (candidate k x)) ≤ _
  rw [primary,ite_eq_left b]
  exact first_cap h w

theorem first_le (_h : 0 < x.2.1) (_p : 0 < x.1.r) (k : ℕ) :
    fee k (primary x) ≤ price k x := Nat.le_add_right _ _

theorem price_le (h : 0 < x.2.1) (p : 0 < x.1.r) (k : ℕ) (b : x.2.2.2 = true) :
    price k x ≤ whole x.2.1 := by
  have g := primary_le h p k b
  unfold price fallback
  split <;> omega

theorem first_floor (h : 0 < x.2.1) (k : ℕ) : x.2.1^12 ≤ fee k x := by
  unfold fee amount whole high low mid
  split_ifs
  · exact Nat.pow_le_pow_right h (by decide)
  · exact Nat.pow_le_pow_right h (by decide)
  · exact le_trans (Nat.pow_le_pow_right h (by decide : 12 ≤ 15)) (Nat.le_mul_of_pos_left _ (by omega))
  · exact le_trans (Nat.pow_le_pow_right h (by decide : 12 ≤ 14)) (Nat.le_add_right _ _)

end NR53.Interval
