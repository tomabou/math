import FastLDMI.Arms.TJ.Coat.Wrap

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Coat

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {G : TF.Book V K n} {u : ℕ → Bool} {Y : Shield.Pins V}
open Shield

def skip (u : ℕ → Bool) (_r : V → K) (i : ℕ) (x : K) : Measured K :=
  ⟨if u i then 0 else x,steps [.read,.read,.jump,.read,.write]⟩

def restore (Y : Pins V) (r : V → K) (i : ℕ) (x : K) : Measured K :=
  ⟨match Y.owner i with
    | none => x
    | some j => r j, steps [.read,.read,.jump,.read,.read,.write]⟩

theorem skip_cost (u : ℕ → Bool) (r : V → K) (i : ℕ) (x : K) :
    (skip u r i x).time ≤ 10 := by change 5 ≤ 10;decide

theorem restore_cost (Y : Pins V) (r : V → K) (i : ℕ) (x : K) :
    (restore Y r i x).time ≤ 10 := by change 6 ≤ 10;decide

def shaded (d : Axis V) (A : Site V K) (D : Finset V) (m : V → V)
    (E : TF.Engine V K) (u : ℕ → Bool) :=
  wrap d A.zone (erased D m A.zone) (skip u) E

def pinned (d : Axis V) (A : Site V K) (Y : Pins V) (E : TF.Engine V K) :=
  wrap d A.zone Y.mask (restore Y) E

structure Stage (h : V → V) (B : Matrix V V K) (A : Site V K)
    (D : Finset V) (m : V → V) (F : TF.Book V K n) (E : TF.Engine V K)
    (u : ℕ → Bool) (c : ℕ) : Prop where
  rule : F.Rule h B A
  hidden : Hidden (erased D m A.zone) F u
  uniform : ∀ Q, Colors B A.zone Q → Mono A.zone Q A.normal → ∀ i, Mono A.zone Q (F.arm i)
  good : TF.Good E (project (erased D m A.zone) F) c

structure Raw (h : V → V) (B : Matrix V V K) (A : Site V K)
    (D : Finset V) (m : V → V) (F : TF.Book V K n) (E : TF.Engine V K)
    (u : ℕ → Bool) (c : ℕ) : Prop where
  rule : F.Rule h B A
  audit : Audit (erased D m A.zone) F u
  uniform : ∀ Q, Colors B A.zone Q → Mono A.zone Q A.normal → ∀ i, Mono A.zone Q (F.arm i)
  run : Partial (erased D m A.zone) E F c

theorem Raw.stage (d : Axis V) (x : Input h B A D m) (a : Raw h B A D m F E u c) :
    ∃ G : TF.Book V K n, Stage h B A D m G (shaded d A D m E u) u (c+60) := by
  obtain ⟨G,y⟩ := Shield.fix (fun i => (a.rule.inside i).1) a.audit
  have q := y.equivalent.rule a.rule
  refine ⟨G,q,hidden (frame q (filter_subset ..) x.zero)
    (y.equivalent.audit a.audit) y.zero,fun _ v z i => y.grade i _ (a.uniform _ v z),?_⟩
  exact wrap_good d (filter_subset ..) a.rule.dim.ge a.run (skip_cost _)
    (fun r i => (y.mask r i).symm) y.pick

theorem Stage.good_pinned (d : Axis V) (x : Assigned D m A F Y) (a : Stage h B A D m F E u c) :
    TF.Good (pinned d A Y E) (project (erased D m A.zone) (locked Y F)) (c+60) :=
  wrap_good d (fun i m => ((x.marked i).mp m).1) a.rule.dim.ge (partial_of_good a.good _)
    (restore_cost _) (fun r i => (x.dot i r).symm) rfl

end Coat

end
end FastLDMI.Arms.TJ
