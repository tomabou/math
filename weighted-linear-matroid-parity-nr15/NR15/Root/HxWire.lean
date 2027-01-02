import NR15.Root.HxBoard
import NR15.Root.HxPay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {v w : Body F} {t : Stage F} {I X D Y : Type} {δ : ℝ} {b c k l : ℕ}

open NR15.Control (Plan)
open Glide (Trigger)
variable {σ μ : ℝ} {d : ℕ}

namespace Engine
open Guard
variable (a : Engine H c δ d μ)

theorem paid_jump (U : I → Stage F) (J : I → Cell H)
    (v : ∀ i, Good a.system (U i) (J i)) (p : ∀ i, a.helm.go (U i) (J i) = true) :
    Paced F (fun i => a.helm.pack (U i) (J i))
      (fun i => let z := a.helm.move (U i) (J i); a.helm.args (U i) z.2 z.1)
      (fun i => a.helm.cost (U i) (J i)) (fun i => a.system.limit (U i)) := by
  have h (i) := a.eligible (v i) (of_decide_eq_true (p i))
  let R i := trigger (J i) (h i)
  let B i := a.helm.pack (U i) (J i)
  let T i := a.helm.cost (U i) (J i)
  let L i := a.system.limit (U i)
  have m : Paced F (fun i => (J i).code) (fun i => ((R i).cap,(a.after (R i)).code)) T L := by
    refine ((a.move.pull R).mono ?_).cap ?_
    · intro i
      change _ ≤ (a.jump (J i)).2
      rw [a.jump_eq _ (h i)] <;> try rfl
    intro i
    change (J i).body.t.limit a.limit ≤ (U i).limit a.limit
    rw [show (J i).body.t = _ from (v i).ok.1]
  have e := Paced.input (F:=F) (a:=B) (T:=T) (Q:=L)
  have k := e.snd.seq m
  refine ((e.fst.pair k.snd).pair k.fst).congr ?_
  intro i
  dsimp only [Helm.args, Helm.pack, helm]
  rw [a.jump_eq _ (h i)] <;> try rfl

theorem wired : a.helm.Wired where
  enter := (pay_entry a.first a.opens.stage a.C a.pay_first).paced _
  test U J _ := (pay_test U J).paced _
  shift U J := a.paid_jump U J

def link : Guard.Link a.helm where
  wired := a.wired
  bound := 4096
  stop _ := le_rfl
  frame _ v := Glide.showAt v.body
  read _ _ _ := rfl
  trimmed t v h := by
    have e : v.body.t = t := h.ok.1
    subst t
    exact v.body.marked.after.trimGood h.clear
  exportPaid := by
    let V t := a.wired.finalState t
    have g (t : Stage F) : (V t).body.t = t := (a.wired.reached t).1.ok.1
    have q (t : Stage F) : Epoch.rate δ a.l (size t) ≤ a.C.up t := by
      linarith only [(sized t).ample a.pos.le a.l,(sized t).budget a.pos.le a.l,
        Growth.Covers.open_bound t a.covers a.pos.le a.upper a.ample]
    exact (pay_leave id V a.pos.le a.l g a.C q).paced _

def exit : Summit.Exit F (Cost.beta (d+1)+μ) :=
  let q : a.C.exponent = Cost.beta (d+1)+μ := by
    unfold Plan.exponent;rw [a.stage,a.loss]
  q ▸ a.link.exit

end Engine
end NR15.Root.High
