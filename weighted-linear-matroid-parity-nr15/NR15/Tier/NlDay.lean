import NR15.Tier.NkDay
import NR15.Boundary.Check
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Anchor


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Ride
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type} {δ : ℝ}
  {t : Stage F} {n d q k j i p r f u : ℕ}
  {V W : t.Snapshot} {X Y Z K J H : Selection t.pairs} {S S₀ : Selection t.rows}
  {b z : Port.Book F} {h : Pitch} {clocks : Mem ℕ} {y : Bunch F} {m : Chart.Marks F}
  {ν : ℤ}
local notation "A" => t.array.matrix
local notation "R" => radius t
local notation "cost₀" => markedCost t.charge V.marks
open NR15.Root.Solo.Relaunch NR15.Payments NR15.Stairs.Gangway
open NR15.Flag.StaticCost NR15.Flag.Lookahead
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

open NR15.Tenure NR15.Tune NR15.Terrain
variable {a : Design} {w ℓ : ℕ} {solver : Tools F δ}
  [NeZero n] {task : Reprice.Task (Ordinary.Name t.pairs S₀) n}
local notation "X₀" => (Snapshot.chosen (Port.view t b))
local notation "Z₀" => (Snapshot.marks (Port.view t b))
local notation "V₀" => shadow t b K
local notation "h₀" => pitch a t w d
local notation "j₀" => latest (a.P (radius t)) clocks a.d
local notation "T₀" => a.target (radius t) w (latest (a.P (radius t)) clocks a.d)
local notation "B₀" => bid a t w
open NR15.Run
variable {U : Type} {xs : ι → U} {T : ι → ℝ} {Q : ι → ℕ} {ts : ι → Stage F}
  {ws ns ds : ι → ℕ} {cs : ι → Mem ℕ} {ys : ι → Bunch F} {bs : ι → Port.Book F}


open NR15.Root.Solo NR15.Marks
variable {S : ℝ} {stop₀ : Pop.StopPoint F} {out : Direct.Storage F} {y₀ j₁ : Mem Bool}
local notation "Y₀" => oldMark t.pairs y₀
local notation "J₀" => oldMark t.pairs j₁
local notation "pair₀" => choice y y₀ b
local notation "k₀" => distance (Snapshot.chosen (Port.view t b)) (oldMark t.pairs y₀)
local notation "P₀" => a.P (radius t)


set_option maxHeartbeats 3400000 in
theorem retry
    (solver : Tools F δ) (c : 2 ≤ a.c)
    (floor : Floor a t w n d) (well : Well t b K)
    (fresh : Fresh (a.P R) a.d clocks)
    (safe : ∀ (u : Mem ℕ) i e, i ≤ a.d →
      Stack.Flow a.d y.2.2 u i e → u i ≤ a.H R*a.H R/4)
    (s : Seat t h₀ 0 clocks task y b K)
    (inside : (j₀)+a.D ≤ a.d)
    (pos : 0 < (V₀).live.card) (bound : (V₀).live.card ≤ w) :
    let out := reopen solver a t w n d clocks y b
    let Y := (Port.view t out.2.2.2).chosen
    let l := distance (V₀).marks (Port.view t out.2.2.2).marks
    out.1 < a.d ∧ out.1+1 ≤ (j₀)+a.D ∧ Fresh P₀ a.d out.2.1 ∧
    Fresh P₀ a.d (revise a.d 0 1 out.2.1) ∧ Boundary.special t out.2.2.2 = Boundary.special t b ∧
    (∀ v, l ≤ v → Spent R (Tail.side R w) P₀ a.d a.D ((P₀)^(j₀)) v clocks (revise a.d 0 1 out.2.1)) ∧
    ∃ (task' : Reprice.Task (Ordinary.Name t.pairs S₀) n), ∃ K₁ W H e,
      Ages.Opened t (a.f R) V₀ X₀ Y W H ((P₀)^(j₀)) ∧
      shadow t out.2.2.2 K₁ = Tail.observed W H ∧
      Well t out.2.2.2 K₁ ∧
      Seat t h₀ (out.1+1) out.2.1 task' out.2.2.1 out.2.2.2 K₁ ∧
      Stack.Flow a.d y.2.2 out.2.2.1.2.2 (out.1+1) e ∧
      (∀ m, Quota a t w j₀ m → w ≤ 2*(V₀).live.card → (V₀).live.card * distance X₀ Y ≤ m →
        R*l ≤ m → R*R*e ≤ m → Reopened solver a t w n d clocks y b (1024*a.allot δ t m)) := by
  let o := (attempt a t w n d clocks y b).exit solver.opening
  obtain ⟨i,e,n₀,above,reach,last,flow,paid,small,_,stop,entry⟩ := glance solver c floor fresh safe s inside
  have made := opened (y₀:=o.2.2.1) (j₁:=o.2.2.2) (ℓ:=j₀)
    solver floor well fresh above reach last pos bound small stop entry
  obtain ⟨bill,fresh₁,deck,task',read,hot,K₁,W,H,got,eq,ok,station⟩ := made
  obtain ⟨both,budget⟩ := double_time (j₁:=o.2.2.2) (d:=d) reach last hot
  have loc : o = (i+1,o.2.1,o.2.2.1,o.2.2.2) := Prod.ext n₀ rfl
  dsimp only [reopen,resumeAt]
  rw [n₀,Nat.add_sub_cancel]
  refine ⟨above,reach,fresh₁,both,rfl,budget,task',K₁,W,H,e,?_,eq,ok,station,?_,?_⟩
  · erw [read];exact got
  · have q := congrArg Prod.snd deck
    erw [q];exact flow
  intro m quota width amount marks pool
  erw [read] at amount
  exact charged_retry (solver:=solver) (d:=d) (y:=o.2.1) (y₀:=o.2.2.1) (j₁:=o.2.2.2)
    floor above reach hot bill paid loc quota width amount marks pool

end NR15.Anchor
