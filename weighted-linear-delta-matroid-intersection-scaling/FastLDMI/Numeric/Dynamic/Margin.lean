import FastLDMI.Numeric.Dynamic.MarginBill

/-!
# Completion and price of a medium-range preparation

The number of remaining scales is used only to prove termination.
The program branches solely on the candidate counts. This proof starts
with raw request costs and ends with the amortized bound and the actual
difference of the final and initial mark arrays.
-/

namespace FastLDMI.Numeric.Dynamic.Margin

open Dispatch Machine Scaling

variable {n M u R D ρ T L s i p q : ℕ}

variable {I A X Y : Type} [Fintype I] [DecidableEq I]
    {F : Frame I Y X} {W : Tasks A Y X} {a : A} {fee elapsed c d : ℕ}
    {y v : Y} {x : X}

variable (cfg : Config n M u R D ρ) (spec : Spec W F a M R D L fee)
    (rate : 0 < fee) (size : Fintype.card I ≤ n) (fits : stretch R ρ * L ≤ M)

include cfg spec rate size fits

theorem Spec.loop (valid : F.Good y s p) (lev : Level R D L i s p)
    (account : Accum F M L R D ρ fee i y elapsed) :
    ∃ x c, Loop W R D y s p x c ∧ Done F n M L R D ρ fee x (elapsed+c) := by
  suffices aux : ∀ j : ℕ, ∀ y s p i elapsed, bits n ≤ i+j →
      F.Good y s p → Level R D L i s p →
      Accum F M L R D ρ fee i y elapsed →
      ∃ x c, Loop W R D y s p x c ∧ Done F n M L R D ρ fee x (elapsed+c) from
    aux (bits n) y s p i elapsed (by omega) valid lev account
  intro j
  induction j with
  | zero =>
    intro y s p i elapsed hj ok level
    have := level.iterations cfg (ok.bound size)
    omega
  | succ j ih =>
    intro y s p i elapsed hj ok level before
    have budget := level.iterations cfg (ok.bound size)
    have lower := level.lower (lt_of_lt_of_le (by decide : 0 < 2) cfg.ratio)
    have roof := level.height cfg (ok.bound size)
    have upper := roof.trans fits
    obtain ⟨v,q,c,run,sound,move,cost⟩ := spec.expand ok lower upper
    have met := checkCost_le R D s p q
    cases test : (grow R D p q).out with
    | true =>
      have grow' : limit R D p < q := of_decide_eq_true test
      have localCost := single cfg rate roof
        (show checkCost R D s p q + moreCost ≤ 128*(D+1) by omega) cost
      have part := before.next move localCost
      obtain ⟨x,k,h,result⟩ := ih _ _ _ _ _ (by omega) sound (level.next grow') part
      refine ⟨x,_,.more run test h,?_⟩
      convert result using 1
      omega
    | false =>
      have stop : q ≤ limit R D p := Nat.le_of_not_lt (of_decide_eq_false test)
      obtain ⟨x,d,commit,out,eq,obs,endCost⟩ := spec.finish ok lower upper run sound stop
      have localCost := single cfg rate roof
        (show checkCost R D s p q + lastCost ≤ 128*(D+1) by omega) cost
      have part := before.next move localCost
      have finalCost := single cfg rate roof (Nat.zero_le _) endCost
      rw [Nat.zero_add] at finalCost
      rw [sound.2,ok.2,← eq] at stop
      have result := part.finish budget cfg.mpos out eq obs stop finalCost
      refine ⟨x,_,.last run test commit,?_⟩
      convert result using 1
      omega

theorem Spec.total :
    ∃ x c, prepare W R D (a,L) x c ∧ Done F n M L R D ρ fee x c := by
  obtain ⟨y,p,c,start,ok,cost⟩ := spec.start
  have lev := Level.first R D L p
  have roof : 8*L ≤ stretch R ρ * L :=
    (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide : 0 < 2) cfg.ratio)).trans
      (lev.height cfg (ok.bound size))
  have h := firstCost_le L
  have met := single cfg rate roof (show initialCost L ≤ 128*(D+1) by omega) cost
  have part : Accum F M L R D ρ fee 0 y (initialCost L+c) := by
    simpa only [Accum,Nat.one_mul,Nat.zero_add] using met
  obtain ⟨x,k,run,result⟩ := spec.loop cfg rate size fits ok lev part
  refine ⟨x,_,⟨y,p,c,k,start,run,rfl⟩,result⟩

end FastLDMI.Numeric.Dynamic.Margin
