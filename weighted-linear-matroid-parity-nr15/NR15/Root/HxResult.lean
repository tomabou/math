import NR15.Root.HxTrial
import NR15.Root.HiOperate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {v w : Body F} {t : Stage F} {I X D Y : Type} {δ : ℝ} {b c k l : ℕ}

variable {σ μ : ℝ} {d : ℕ}
open NR15.Flag.Ordered.Bottom.Pass

namespace Trial
variable (U : I → Trial H c)
local notation "B" => (fun i => Trial.box (U i))
local notation "T" => (fun i => Trial.t (U i))
local notation "N" => (fun i => wide (T i))
local notation "R" => (fun i => high (T i))
local notation "G" => (fun i => Trial.g (U i))
local notation "K" => (fun i => Body.K (Trial.v (U i)))

open scoped symmDiff
variable (P : Program H δ c) (s : 0 ≤ δ)
    (α : Passes F σ) (β : SignedTerminal.Solver α) (e : Boot.Safe d σ μ)
    (m : ∀ x : Attempt F c, Move x.v Y) (q : ∀ x : Attempt F c, x.Success (m x))
    (p : Performs Attempt.v Attempt.input m δ k l H.k Attempt.count)

def capacity (t : Stage F) (j l : ℕ) :=
  t.limit j + Epoch.factor l (total (size t))

def flips (x : Trial H c) (w : Cell H) :=
  ((x.t.read x.v.x).chosen ∆ (x.t.read w.body.x).chosen).card

structure Outcome (x : Trial H c) (w : Cell H) (g : ℕ) (fee δ : ℝ)
    (k l d : ℕ) (μ : ℝ) (r : ℕ) : Prop where
  stage : w.body.t = x.t
  valid : w.Stable c
  tick : w.body.j = x.v.j + 1
  dual : (x.t.read w.body.x).dual = (x.t.read x.v.x).dual
  answer :
    let z := x.t.read x.v.x
    let y := x.t.read w.body.x
    Root.Capped x.t.array.matrix (markedCost x.t.charge z.chosen) z.dual z.chosen z.live
      y.chosen y.live x.g g
  low : 1 ≤ fee
  bill : fee + w.credit δ k ≤ x.u.credit δ k +
    x.charge δ d μ r (x.flips w) + allowance δ l x.t (x.flips w)

include P s e q p
set_option maxHeartbeats 980000 in
theorem step :
    ∃ W : I → Cell H, ∃ g : I → ℕ, ∃ f : I → ℝ,
      (∀ i, Outcome (U i) (W i) (g i) (f i) δ k l d μ (Consumption.degree α β)) ∧
      Paced F B (fun i => (g i,(W i).code)) f (fun i => capacity (T i) α.delay l) := by
  obtain ⟨y,h,b⟩ := run U P s α β e
  let A (i) : Attempt F c :=
    ⟨(U i).v,G i,y i,(U i).ok.1,(U i).room,(U i).pos,(U i).le,h i⟩
  let M i := m (A i)
  let u i := (U i).u
  let W i := (u i).next (M i)
  let a i := (U i).charge δ d μ (Consumption.degree α β) (A i).count
  let v i := (u i).fee (M i)
  let f i := a i + v i
  let L i := capacity (T i) α.delay l
  have h₁ i := (q (A i)).toValid
  have h₂ i := (u i).maintenance (M i) P (U i).ok (h₁ i) (p.bill _)
  have a₁ (i) : 1 ≤ a i := (U i).room_fee s _ _ _ _
  have v₁ (i) : 1 ≤ v i := by
    obtain ⟨e₁,e₂,e₃,e₄⟩ := (h₂ i).2.1
    unfold v Cell.fee
    linarith only [e₁,e₂,e₃,e₄]
  refine ⟨W,fun i => (y i).1,f,fun i => ⟨(h₁ i).stage,(h₂ i).1,(h₁ i).clock,
    (q (A i)).dual,stage_exact _ (q (A i)),
    (a₁ i).trans (le_add_of_nonneg_right (zero_le_one.trans (v₁ i))),?_⟩,?_⟩
  · have g : (U i).flips (W i) = (A i).count := by
      change (((A i).v.t.read (A i).v.x).chosen ∆
        ((A i).v.t.read (m (A i)).w.x).chosen).card = _
      rw [(q (A i)).chosen]
      exact congrArg Finset.card (A i).correct.spent
    rw [g]
    have z : v i + (W i).credit δ k ≤
        (u i).credit δ k + allowance δ l (T i) (A i).count := (h₂ i).2.2
    change a i + v i + _ ≤ (u i).credit δ k + a i + _
    linarith only [z]
  have z := Cell.operate Attempt.v Attempt.input Attempt.count m p P A
    (fun i => (u i).s) (fun i => (U i).ok) h₁
  have r : Paced F B y f L := (b.mono (fun i =>
    le_add_of_nonneg_right (zero_le_one.trans (v₁ i)))).cap (fun i => Nat.le_add_right _ _)
  have j := Paced.input (F:=F) (a:=B) («T»:=f) (Q:=L)
  exact r.fst.pair ((j.fst.pair (j.fst.fst.pair (j.snd.pair r))).seq
    ((z.mono (fun i => le_add_of_nonneg_left (zero_le_one.trans (a₁ i)))).cap
      (fun i => Nat.le_add_left _ _)))

end Trial
end NR15.Root.High
