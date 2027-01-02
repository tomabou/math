import NR53.TieLabHidden
import NR53.SeatsCount

/-! State-independent lists, including full visibility, define a concrete lens for the paid controller. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}

section
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open NR53.Interval.Restarting
variable {c : Fin a.1.2 → ℤ} {n N : ℕ}

theorem hidden_low {Q : Scope F} (q : InView Q a s N A w L) (t : visible a = ∅) :
    errorCount a s < radius a := by
  rw [errorCount,t,mismatch,inter_empty,inter_empty,distance_self]
  exact pow_pos q.positive _

/-! Only the row prefix contributes to the size of each owner. At most u⁸ owners are skipped. -/
section
open Nested.Seats

def heads (s : State F) := s.2.1.1.1.1.1.2.1

def census (s : State F) := (counts (heads s) (height s)).1

def mask (a : Settings) (s : State F) :=
  tab false a.1.2 (fun i => decide (a.2.1.1^5 ≤ a.2.1.2) &&
    decide (census s (owner s i) ≤ a.2.1.1^4))

def small (a : Settings) (s : State F) : Settings :=
  (a.1,a.2.1,a.2.2.1,mask a s)

theorem small_visible {i : Fin a.1.2} :
    i ∈ visible (small a s) ↔ a.2.1.1^5 ≤ a.2.1.2 ∧
      census s (names a s i) ≤ a.2.1.1^4 := by
  change i ∈ chosen a.1.2 (mask a s) ↔ _
  simp [mask,names,tab,i.isLt]

theorem small_low (h : a.2.1.2 < a.2.1.1^5) : visible (small a s) = ∅ := by
  apply eq_empty_of_forall_notMem
  exact fun _ e => (not_le.mpr h) (small_visible.mp e).1

theorem sum_census (s : State F) (G : Finset ℕ) :
    (∑ i ∈ G, census s i) ≤ height s := by
  unfold census
  simp only [hist,freq,card_filter]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g:=fun _ => 1) (fun i _ => ?_)) (by simp)
  rw [← card_filter]
  apply card_le_one.mpr
  intro j a k b
  exact (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2

theorem large_card (l : height s ≤ a.2.1.1^12)
    (t : a.2.1.1^5 ≤ a.2.1.2) (u : 0 < a.2.1.1) :
    (hidden (small a s) s ∅).card ≤ radius a := by
  let G := hidden (small a s) s ∅
  have v : G.card * a.2.1.1^4 ≤ height s := by
    apply le_trans _ (sum_census s G)
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i h
    obtain ⟨j,y,rfl⟩ := mem_image.mp h
    have z := (mem_sdiff.mp y).2
    exact le_of_not_gt fun v => z (mem_union_left _ (small_visible.mpr ⟨t,v.le⟩))
  apply le_of_mul_le_mul_right _ (pow_pos u 4)
  exact v.trans (l.trans_eq (by unfold radius; ring))

theorem small_affordable (l : height s ≤ a.2.1.1^12)
    (t : a.2.1.1^5 ≤ a.2.1.2) (u : 0 < a.2.1.1) :
    affordable (small a s) s A := by
  refine ⟨∅,?_,(large_card l t u).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))⟩
  intro J S K T _ _ _
  simp [mismatch,distance]

end

end

/-! A single histogram pass over the row slots and a scalar test for every original pair. -/
section
variable {T : I → ℝ} {x : I → Data F}
open NR53.Interval.Restarting
variable {Q : Scope F} {ρ : Repricer F} {W : Data F → ℝ}
open Nested.Seats

theorem fixed_heads : Fixed F (@heads F) := by
  have z := Fixed.var (F:=F) (X:=State F)
  exact z.snd.fst.fst.fst.fst.fst.snd.fst

theorem fixed_height : Fixed F (@height F) := by
  have z := Fixed.var (F:=F) (X:=State F)
  exact z.snd.fst.fst.fst.fst.fst.fst.snd

theorem pay_census (y : I → State F) (b : Budget T)
    (m : ∀ i, (height (y i):ℝ) ≤ T i) :
    Paid F y (fun i => census (y i)) T := by
  have z := Fixed.var (F:=F) (X:=(State F × ℕ) × Nested.Seats.Pair)
  have k := (z.fst.fst.seq fixed_heads).get z.fst.snd
  have e := z.snd.fst.get k
  have t : Paid F y (fun i => counts (heads (y i)) (height (y i))) T :=
    fixed_height.payScan ((Fixed.num 0).empty.pair (Fixed.num 0).empty)
      ((z.snd.fst.put k (e.inc (Fixed.num 1))).pair (z.snd.snd.put z.fst.snd e)) y b m
  exact t.fst

theorem fixed_owner : Fixed F (fun z : State F × ℕ => owner z.1 z.2) := by
  have t := Fixed.var (F:=F) (X:=State F × ℕ)
  exact (t.fst.seq fixed_heads).get (t.fst.snd.fst.snd.snd.fst.get t.snd)

theorem pay_mask (b : Budget T) (m : ∀ i, (height (x i).2:ℝ) ≤ T i)
    (p : ∀ i, ((x i).1.1.2:ℝ) ≤ T i) :
    Paid F x (fun i => mask (x i).1 (x i).2) T := by
  have t := Paid.input (F:=F) (a:=x) (T:=T)
  have c := t.snd.seq (pay_census (fun i => (x i).2) b m)
  have z := Fixed.var (F:=F) (X:=(Data F × Mem ℕ) × ℕ)
  have u := z.fst.fst.fst.snd.fst
  have h := ((z.fst.fst.snd.pair z.snd).seq fixed_owner)
  have j := ((u.fst.seq (fixed_power 5)).leN u.snd).both
    ((z.fst.snd.get h).leN (u.fst.seq (fixed_power 4)))
  have n := Fixed.var (F:=F) (X:=Data F × Mem ℕ)
  exact (t.pair c).seq (n.fst.fst.fst.snd.payTab (.bit false) j _ b p)

theorem pay_small (b : Budget T) (m : ∀ i, (height (x i).2:ℝ) ≤ T i)
    (p : ∀ i, ((x i).1.1.2:ℝ) ≤ T i) :
    Paid F x (fun i => small (x i).1 (x i).2) T := by
  have t := (Paid.input (F:=F) (a:=x) (T:=T)).fst
  exact t.fst.pair (t.snd.fst.pair (t.snd.snd.fst.pair (pay_mask b m p)))

end

end NR53.Branched.Rescan.Renew
