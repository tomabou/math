import NR15.Cedar.Blank
import NR15.Root.HighPlace
import NR15.Root.HighExchange
import NR53.WindowOrdinary

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {c k : ℕ}
open NR15.Flag.Aux.Epoch (unit)
open NR15.Flag.Ordered.Bottom.Pass.Harbor

open NR53.Phys NR53.Phys.Bands NR53.Front NR53.Wedge NR53.Skew NR53.Skew.Hubs

theorem blank {t : Stage F} {x : Digit.Frame F} (m : Crest.Marked t x)
    (l : Window.blank (warehouse x)) :
    Window.Stored (warehouse x) (Window.initial (warehouse x)) := by
  let z := warehouse x
  obtain ⟨n,U,H,inst,_,D,R,P,_,_,_,a⟩ := m.stored.full.ready
  have r : Window.axes z = n := a.length
  have e (i : Fin n) : z.2 i.val = blankPile F := congrFun l i.val
  change Window.Stored z (Window.initial z)
  refine ⟨?_,m.stored.ordered,?_⟩
  · rw [r]
    unfold Window.Displays
    rw [(printed a.stack.root.data).1,(printed a.stack.root.data).2]
    have j : ∀ i : Fin n, (piles n (start z 0) i).2.1 = 0 := by
      intro i
      change (z.2 i.val).2.1 = 0
      rw [e];rfl
    have p := Uncut.seed (A:=D.B) (Wedge.home R) (piles n (start z 0))
      (fun i => by simp only [Wedge.home,R.own]) j
      (fun i j e => a.stack.clean i j ((home_iff _ _ _).mp e))
    refine ⟨_,_,_,_,p,?_,?_⟩
    · intro i
      rw [Window.initial,r,rectangle_in _ (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt)]
      simp
    intro i j e
    rw [Window.initial,r,rectangle_in _ (Nat.succ_lt_succ e) (Nat.succ_lt_succ j.isLt)]
    have h := a.stack.root.data.mat i j
    change i.val < (start z 0).1.1.1.1.1.2 at e
    rw [Front.edge,ite_eq_left e] at h
    simpa using! h
  rw [r]
  intro i
  rw [e]
  exact ⟨Iff.rfl,fun _ h => False.elim ((Nat.not_lt_zero _) h)⟩

def seed (t : Stage F) : Body F :=
  ⟨t,Dawn.frame t,Window.initial (warehouse (Dawn.frame t)),0,Window.natural (warehouse (Dawn.frame t)),Dawn.marked t⟩

theorem valid_seed (t : Stage F) (a : 4194304 ≤ c) : (seed t).Valid c := by
  refine Body.ready a (Nat.zero_le _) ?_ (Dawn.fresh t) (Window.blank.order rfl) (Dawn.situated t) ?_ (blank (seed t).marked rfl) (Cedar.blank (fun _ _ => rfl)) (Cedar.uniq_blank (fun _ _ => rfl)) (no_tips (fun _ _ => rfl))
  · exact fun d _ _ b => False.elim ((Nat.not_lt_zero d) b)
  · intro i
    rw [Meter.value, show Ridge.high (seed t).poles i = 0 from rfl,sum_range_zero]
    exact Nat.zero_le _

theorem seed_load (t : Stage F) : (seed t).load = 0 := by
  unfold Body.load Balance.load Balance.potential Balance.total
  rw [sum_eq_zero (fun i _ => ?_),mul_zero]
  rw [Meter.value, show Ridge.high (seed t).poles i = 0 from rfl,sum_range_zero,mul_zero]

end NR15.Root.High
