import NR53.MassBalance
import NR53.MassTags

/-! An ordinary axis receives at most two local transfers, once on leaving the old large part and once on joining a new one. The argument works on the short row side separately. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex.Mass
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}

def coin (n : ℕ) (p : Mem ℕ) (g : Mem Bool) (i : ℕ) :=
  if Large n p i then if g i then (0:ℕ) else 2 else 1

def coins (n w : ℕ) (p : Mem ℕ) (g : Mem Bool) := ∑ i ∈ range w, coin n p g i

theorem coins_le : coins n w p g ≤ 2*w := by
  have y : coins n w p g ≤ ∑ _i ∈ range w, (2:ℕ) := by
    apply sum_le_sum
    intro i _
    unfold coin;split_ifs <;> decide
  simpa [Nat.mul_comm] using y

theorem Later.coins_le (a : Later n o₁ o₂) (h : w ≤ n) : coins n w p o₂ ≤ coins n w p o₁ := by
  apply sum_le_sum
  intro i y
  have d := a i ((mem_range.mp y).trans_le h)
  unfold coin;split_ifs <;> first | omega | tauto

theorem Side.change (a : Side n p u g o) (c : Crossing n m p u)
    (h : i < n) (q : ¬Large n p i) (v : Large n u i) : g i = o := by
  by_contra l
  have f := a.steady _ h l
  have k := a.group_same c (by rwa [a.uniform i h]) (rep c.coarse h)
  have d : group n p i = group n u i := by
    rw [← Flex.same (c.fine.fixed i h),f,k,Flex.same (c.coarse.fixed i h)]
  exact q (by rw [Large,d];exact v)

theorem Side.debit (a : Side n p u g o) (c : Crossing n m p u) (l : i < n) :
    coin n (landing p u o) g i + (if ¬Large n p i ∧ Large n u i then 1 else 0)
      = coin n (basisOf p u o) g i := by
  by_cases d : Large n p i
  · have e := c.refines.large l d
    cases o <;> simp [coin,basisOf,landing,d,e]
  by_cases h : Large n u i
  · have e := a.change c l d h
    cases o <;> simp [coin,basisOf,landing,d,h,e]
  cases o <;> simp [coin,basisOf,landing,d,h]

/-! Local transfers on a side are charged injectively to ordinary axes on that side. A pair that straddles the cutoff is charged to the endpoint that is present. -/
def tagAt (n m : ℕ) (p u : Mem ℕ) (w r : ℕ) :=
  if r < w then r else otherAt (tables n m p u) r

theorem marked (c : Crossing n m p u) (a : i ∈ detached n m p u o w) :
    p (tagAt n m p u w i) = i ∧ tagAt n m p u w i ∈ shifted n w p u := by
  obtain ⟨h,e,d⟩ := mem_filter.mp a
  have l := mem_range.mp h
  obtain ⟨x,y,_⟩ := e.mate l c.refines c.fine c.coarse
  have v : p (tagAt n m p u w i) = p i := by unfold tagAt;split;exact rfl;exact y
  have r : tagAt n m p u w i < w := by unfold tagAt;split <;> omega
  have t : tagAt n m p u w i < n := by unfold tagAt;split;exact l;exact x
  have g : u (tagAt n m p u w i) = u i := by rw [← c.refines _ t,v,c.refines _ l]
  exact ⟨v.trans e.1,mem_filter.mpr ⟨mem_range.mpr r,
    mt (large_congr v).mp e.2.1,(large_congr g).mpr e.2.2.1⟩⟩

theorem local_charge (c : Crossing n m p u) :
    (detached n m p u o w).card ≤ (shifted n w p u).card := by
  apply card_le_card_of_injOn (tagAt n m p u w)
  · exact fun _ e => (marked c e).2
  intro i hi j hj h
  exact (marked c hi).1.symm.trans ((congrArg p h).trans (marked c hj).1)

theorem line_charge (c : Crossing n m p u) :
    localCount (series F t b o n m p u) n b ≤ (shifted n (span m n b) p u).card := by
  rw [localCount,hits_eq]
  refine le_trans (card_le_card ?_) (local_charge (o:=o) c)
  intro i h
  obtain ⟨d,e,_⟩ := mem_filter.mp h
  rcases (emitted (F:=F) (t:=t) (b:=b) (o:=o) c (mem_range.mp d)).2.2 with y|y|y
  · exact (by omega : False).elim
  · exact y.2
  exact (by have := y.1;omega : False).elim

theorem line_other (c : Crossing n m p u) {b' : Bool} (x : b ≠ b') :
    localCount (series F t b o n m p u) n b' = 0 := by
  apply idle_hits
  intro i h w
  exact x ((emitted (F:=F) (t:=t) (b:=b) (o:=o) c h).2.1.symm.trans w.2)

theorem pair_count (c : Crossing n m p u) :
    localCount (sectionTape F t o n m p u) (n+n) b ≤ (shifted n (span m n b) p u).card := by
  have e : localCount (sectionTape F t o n m p u) (n+n) b =
      localCount (series F t true o n m p u) n b + localCount (series F t false o n m p u) n b :=
    hits_join _
  rw [e]
  cases b
  · rw [line_other c (Ne.symm Bool.false_ne_true),zero_add];exact line_charge c
  rw [line_other c Bool.false_ne_true,add_zero];exact line_charge c

theorem pair_pay (c : Crossing n m p u) (s : Side n p u g o) :
    coins n (span m n b) (landing p u o) g + localCount (sectionTape F t o n m p u) (n+n) b ≤
      coins n (span m n b) (basisOf p u o) g := by
  have e : span m n b ≤ n := by cases b;exact le_rfl;exact c.size
  refine (Nat.add_le_add le_rfl (pair_count c)).trans_eq ?_
  rw [coins,shifted,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i h
  exact s.debit c ((mem_range.mp h).trans_le e)

end NR53.Held.Online.Flex.Mass
