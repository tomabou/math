import NR15.Root.HxRates
import NR15.Root.HxResult
import NR15.Root.HiCombine
import NR15.Root.HighDeploy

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

structure Engine (H : Kit F) (c : ℕ) (δ : ℝ) (d : ℕ) (μ : ℝ) where
  k : ℕ
  l : ℕ
  r : ℕ
  m : ℕ
  limit : ℕ
  large : H.k ≤ m
  ample : l ≤ m
  price : r ≤ m
  C : Plan
  stage : C.stage = d
  loss : C.loss = μ
  covers : Growth.Covers F C m
  pos : 0 < δ
  upper : δ ≤ C.loss
  program : Program H δ c
  initial : Stage F → Body F
  opens : Opens initial c δ k l
  next : Trial H c → Cell H
  number : Trial H c → ℕ
  fee : Trial H c → ℝ
  success : ∀ x, Trial.Outcome x (next x) (number x) (fee x) δ k l d μ r
  step : Paced F Trial.box (fun x => (number x,(next x).code)) fee (fun x => x.t.limit limit)
  after : Trigger H c → Cell H
  charge : Trigger H c → ℝ
  advance : ∀ x, Glide.Ended x (after x) δ k m (charge x)
  move : Paced F (fun x : Trigger H c => x.cell.code) (fun x => (x.cap,(after x).code)) charge (fun x => x.t.limit limit)

theorem engine (P : Program H δ c) (s : 0 < δ) (b : δ ≤ μ)
    (α : Passes F σ) (β : SignedTerminal.Solver α) (e : Boot.Safe d σ μ)
    (a : 4194304 ≤ c) (v : CanPivot F δ c H.k) : Nonempty (Engine H c δ d μ) := by
  obtain ⟨k,l,⟨V,p⟩,Y,m,q,f⟩ := available s.le a v
  obtain ⟨W,n,y,z,h⟩ := Trial.step (H:=H) (c:=c) id P s.le α β e m q f
  let r := Consumption.degree α β
  let j := 5000 + r + k + l + H.k + 1
  let M := Glide.lift j
  have u : j ≤ M := Glide.lift_big j
  obtain ⟨A,R,g,w⟩ := Glide.deliver (H:=H) (c:=c) (l:=j) (k:=k) id s P a
    (by unfold j;omega) (by unfold j;omega) (by unfold j;omega)
  obtain ⟨C,t,d₀,v⟩ := Growth.plan F d e.pos.le M
  have x₀ : Growth.Poly (F:=F)
      (fun t => Trial.capacity t α.delay l + Epoch.factor M (total (size t))) :=
    ((Growth.Poly.lag α.delay).add (Growth.work l)).add (Growth.work M)
  obtain ⟨i,cap⟩ := x₀
  refine ⟨⟨k,l,r,M,i,?_,?_,?_,C,t,d₀,v,s,(b.trans d₀.ge),P,V,p,W,n,y,z,?_,A,R,g,?_⟩⟩
  · exact le_trans (by unfold j;omega : H.k ≤ j) u
  · exact le_trans (by unfold j;omega : l ≤ j) u
  · exact le_trans (by unfold j;omega : r ≤ j) u
  · exact h.cap (fun x => (Nat.le_add_right _ _).trans (cap x.t))
  · exact w.cap (fun x => (Nat.le_add_left _ _).trans (cap x.t))

namespace Engine
variable (a : Engine H c δ d μ)

def first (t : Stage F) := Cell.install H (a.initial t)

theorem first_valid (t : Stage F) : (a.first t).Stable c :=
  Cell.installed a.program _ (a.opens.valid t)

theorem first_credit (t : Stage F) : (a.first t).credit δ a.k ≤ a.C.up t := by
  have j := Cell.held (k:=a.k) a.program _ (a.opens.valid t) a.large
  rw [a.opens.stage] at j
  have v := Growth.Covers.open_bound t a.covers a.pos.le a.upper a.ample
  have w := Growth.Covers.open_bound t a.covers a.pos.le a.upper (le_refl a.m)
  have h := (sized t).ample a.pos.le a.l
  have k := (sized t).budget a.pos.le a.l
  unfold first
  linarith only [j,v,w,a.opens.credit t,h,k]

theorem pay_first : Paid F Stage.input (fun t => (a.first t).code) a.C.up := by
  have z (j : ℕ) (u : j ≤ a.m) (t : Stage F) : Epoch.reserve δ j (size t) ≤ a.C.up t := by
    linarith only [Growth.Covers.open_bound t a.covers a.pos.le a.upper u,
      (sized t).ample a.pos.le j,(sized t).budget a.pos.le j]
  exact (a.opens.start.mono (z a.l a.ample)).seq
    ((Cell.pay_install a.program a.initial a.opens.valid a.large).mono
      (fun t => by rw [a.opens.stage];exact z a.m le_rfl t))

theorem step_cost (x : Trial H c) : a.fee x + (a.next x).credit δ a.k ≤
    x.u.credit δ a.k + a.C.call x.t x.g + a.C.flip x.t*x.flips (a.next x) := by
  have h := Growth.Covers.estimate x.t a.covers a.pos.le a.upper a.large a.price a.ample x.pos
    (x.flips (a.next x))
  rw [a.stage,a.loss] at h
  refine (a.success x).bill.trans ?_
  rw [add_assoc (x.u.credit δ a.k),add_assoc (x.u.credit δ a.k)]
  exact add_le_add_right h _

theorem shift_cost (x : Trigger H c) : a.charge x + (a.after x).credit δ a.k ≤
    x.cell.credit δ a.k + a.C.call x.t x.cap := by
  refine (a.advance x).credit.trans (add_le_add_right ?_ _)
  unfold Trigger.pool Trigger.cap Trigger.first Glide.limit
  split
  · exact Growth.Covers.low x.t a.covers a.pos.le a.upper (le_refl _) (by decide)
  exact Growth.Covers.full x.t a.covers a.pos.le a.upper (le_refl _)

end Engine
end NR15.Root.High
