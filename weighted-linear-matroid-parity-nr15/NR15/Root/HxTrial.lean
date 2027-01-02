import NR15.Root.HiInstance
import NR15.Root.HighReserve

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {I X D Y : Type} {δ : ℝ} {b c k l : ℕ}

variable {σ μ : ℝ} {d : ℕ}
open NR15.Flag.Ordered.Bottom.Pass

structure Trial (H : Kit F) (c : ℕ) where
  u : Cell H
  ok : u.Stable c
  room : u.body.j < maxClock u.body.t
  g : ℕ
  pos : 0 < g
  le : g ≤ u.body.t.rows

namespace Trial
variable (x : Trial H c)

abbrev v := x.u.body
abbrev t := x.v.t
def box := (x.u.code,x.g)
def gate (d : ℕ) := Cost.selectGate d (high x.t) x.g
def tip (δ : ℝ) := Epoch.rate δ H.k (size x.t)

structure Given (d : ℕ) (a : Hybrid F) : Prop where
  stage : a.a.d.t = x.t
  frame : a.a.d.x = x.v.x
  gate : a.a.gate = x.gate d

variable {a : Hybrid F}

theorem Given.bounds (h : x.Given d a) :
    BandCost.Limits a d (wide x.t) (high x.t) x.g := by
  refine ⟨?_,?_,?_,high_le _,x.pos,?_,h.gate⟩
  · rw [h.stage]
    unfold high Stage.rows
    omega
  · rw [h.stage]
    unfold wide Stage.pairs
    omega
  · rw [h.stage]
    unfold wide Stage.rows Stage.pairs
    omega
  have : x.g ≤ x.t.rows := x.le
  unfold high
  omega

theorem Given.K (h : x.Given d a) : Window.Stored (warehouse a.a.d.x) x.v.K := by
  rw [h.frame,← x.v.frame]
  exact x.ok.1.point.table

theorem covers (s : 0 ≤ δ) : (high x.t:ℝ) ≤ x.tip δ :=
  (Nat.cast_le.mpr (high_rank x.t)).trans (rank_rate x.t s H.k)

theorem budget (s : 0 ≤ δ) : 1 ≤ x.tip δ := (sized _).ample s _

theorem obtain_data (P : Program H δ c) (d : ℕ) :
    ∃ a : Hybrid F, x.Given d a ∧
      a.w = H.read (size x.t) x.v.d x.v.K x.u.s (x.gate d) := by
  obtain ⟨a,⟨t,w,g⟩,e⟩ := P.query _ _ _ _ (x.gate d) x.ok.1.point x.ok.2
  exact ⟨a,⟨t.trans x.v.stage,w.trans x.v.frame,g⟩,e⟩

end Trial
end NR15.Root.High

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {I X D Y : Type} {δ : ℝ} {b c k l : ℕ}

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

theorem read (P : Program H δ c) (s : 0 ≤ δ) (d : ℕ) :
    ∃ A : I → Hybrid F, (∀ i, (U i).Given d (A i)) ∧
      Paid F B (Consumption.input A K N R G) (fun i => (U i).tip δ) := by
  choose A f a using fun i => (U i).obtain_data P d
  refine ⟨A,f,?_⟩
  let J i := (U i).tip δ
  have x := Paid.input (F:=F) (a:=B) («T»:=J)
  have e : Budget J := fun i => (U i).budget s
  have b := x.fst.fst.snd.fst
  have c₀ := b.snd.fst
  have m := c₀.fst.fst.fst
  have dims : Fixed F (fun p : ℕ × ℕ =>
      (1048576*(p.2+p.1+1),1048576*(p.1+1))) := by circuit
  have sizes := m.thenFixed dims e
  have z := (sizes.snd.pair x.snd).seq (Cost.paid_selectGate F d R G e
    (fun i => (U i).covers s))
  have r := P.pay_read (fun i => size (T i)) (fun i => (U i).v.d) K
    (fun i => (U i).u.s) (fun i => (U i).gate d)
    (fun i => (U i).ok.1.point) (fun i => (U i).ok.2)
  have c₁ : Paid F B (fun i => data (size (T i)) (U i).v.d (K i)) J := by
    refine b.congr ?_
    intro i
    change (U i).v.code.2.1 = _
    rw [(U i).v.code_eq]
  have w := (c₁.pair (x.fst.snd.pair z)).seq r
  let base := (((c₀.fst.fst.pair c₀.snd).pair b.snd.snd).pair w).pair (sizes.snd.pair x.snd)
  refine (base.pair sizes.fst).congr ?_
  intro i
  change (((( ((T i).array,bare (U i).v.x),K i),_),R i,G i),N i) =
    ((((((A i).a.d.t.array,bare (A i).a.d.x),K i),(A i).w),R i,G i),N i)
  rw [(f i).stage,(f i).frame,a i]

end Trial
end NR15.Root.High

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {I X D Y : Type} {δ : ℝ} {b c k l : ℕ}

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

abbrev charge (x : Trial H c) (δ : ℝ) (d : ℕ) (μ : ℝ) (k f : ℕ) :=
  x.tip δ + Consumption.tariff d μ k (wide x.t) (high x.t) x.g f

theorem room_fee (x : Trial H c) (s : 0 ≤ δ) (d : ℕ) (μ : ℝ) (k f : ℕ) :
    1 ≤ x.charge δ d μ k f :=
  (x.budget s).trans (le_add_of_nonneg_right (by
    unfold Consumption.tariff Cost.rootRate; positivity))

theorem run (P : Program H δ c) (s : 0 ≤ δ) (α : Passes F σ)
    (β : SignedTerminal.Solver α) (e : Boot.Safe d σ μ) :
    ∃ y : I → Root.Output, (∀ i, Root.Correct (T i) (U i).v.x (G i) (y i)) ∧
      Paced F B y (fun i => (U i).charge δ d μ (Consumption.degree α β)
        (Crest.changed (T i) (y i)).card) (fun i => (T i).limit α.delay) := by
  obtain ⟨a,p,z⟩ := read U P s d
  obtain ⟨y,h,b⟩ := Consumption.run a K (fun i => Given.K (U i) (p i)) α β e
    (fun i => Given.bounds (U i) (p i))
    (j:=fun _ => 1) (q:=fun i => Study.span (T i)) (c:=20)
    (fun i => by rw [(p i).frame];exact (U i).ok.1.restart)
    (fun i => by rw [(p i).stage];change 1 ≤ 20*((T i).pairs+(T i).rows);have := (T i).bounds;omega)
    (fun i => by rw [(p i).stage];exact le_rfl)
  refine ⟨y,fun i => by
    have w := h i
    rw [(p i).stage,(p i).frame] at w
    exact w,?_⟩
  apply Paced.seq ((z.mono ?_).paced _)
  · refine (b.mono ?_).cap ?_
    · intro i
      unfold Consumption.price
      rw [(p i).stage]
      exact le_add_of_nonneg_left (zero_le_one.trans ((U i).budget s))
    intro i
    unfold BandCost.Bare.waits
    rw [(p i).stage]
  intro i
  exact le_add_of_nonneg_right (by unfold Consumption.tariff Cost.rootRate; positivity)

end Trial
end NR15.Root.High
