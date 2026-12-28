import GMP.Batch.Prefix
import GMP.Certificates
import GMP.Serial
import UMP.HIShellDecodePhase
import UMP.HIRecordedPass

/-!
# Reading a truncated sequence of regular shell minors

The endpoint decoder and full-sweep theorem are from Matoya's UMP library.
A strict prefix requires a separate argument because the history extracted
at the end of an uncapped run gives no intermediate labels. We use only
the steps actually taken by the capped device, and recover its labels
from occupied positions and its singleton mask.
-/

namespace GMP.Batch

open UMP UMP.HI UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout
open UMP.Root.UnitStep.Stack UMP.Shell.Chain UMP.Augment
open Finset Matrix
open scoped symmDiff

variable {I J R E F : Type} {n r a k : ℕ} {L start tip : I → ℕ} {m : Menu I n}
    [Field F] {g : Fin n → I} {s t : Selection n} {w : Tape I n}
    {Z W : Finset (Fin r)} {B : Table I E F r} {x : I → Selection n → E}
    {b : Tower F (Cell L m r) ↥Z R} {qs : List (R × R)}
    {A : PairMatrix F r n} {hZ : Completed A s Z}

section
variable [Fintype J] [DecidableEq J] [DecidableEq I] [Fintype I]
  [AddCommGroup E] [Module F E] [Fintype R] [DecidableEq R] {bill : ℕ}

/-- The same physical readout works at an early return. -/
theorem decode (ok : Genuine g L m) (nd : ∀ i j, (m i j).Nodup) (law : Law B)
    (span : ∀ i, start i + L i ≤ 2*a+1) (bits : ∀ i, tip i ≤ 1)
    (grade : Complementary (2*a+1) (stage start (2*a+1)) B)
    (bi : Complementary 1 (exterior tip) B)
    (size : Fintype.card J = 2*a+1) (read : Unroll a J b qs)
    (cover : Rolls start tip a J b qs)
    (sound : Tower.Sound a (a+1) (height start (2*a+1)) b bill)
    (x : I → Selection n → E) (s : Selection n) (k : ℕ) :
    let D := table B x L m
    let u := begin b.d qs k (b.load D fun _ => true)
    let out := readStack s a b u.pivots u.table
    u.visits ≤ bill ∧ u.pivots.length ≤ k ∧
      ∃ w, HI.Face.Stair.History B g m x Z a s u.pivots.length out.1 out.2 w ∧
        (u.pivots.length < k → ¬ ∃ t W v, Trial B g m x w Z a s out.1 out.2 t W v) := by
  intro D u out
  have pr := begin_spec b.d qs k (b.load D fun _ => true)
  by_cases lt : u.pivots.length < k
  · unfold out
    rw [show u = _ from pr.endAt lt]
    obtain ⟨budget,_,w,it,_,no⟩ :=
      decoded_phase ok nd law span bits grade bi size read cover sound x s
    have length := pr.limit
    rw [pr.endAt lt] at length
    exact ⟨budget,length,w,it.run,fun _ => no⟩
  have graded := physical_grade (m := m) x span grade
  have skew : ∀ i j, D i j = -D j i :=
    fun i j => full_skew law.skew (locate x i) (locate x j)
  obtain ⟨first,_,all,_,_,visits⟩ := sound.listed D graded skew (fun _ => true) qs
  have roots : SourceMask b (b.load D fun _ => true) Z := by
    intro z
    rw [first]
    exact ⟨fun _ => z.property, fun _ => rfl⟩
  have known : ∀ p ∈ u.pivots, p.1 ∈ qs := fun _ hp =>
    stack_pivots_mem b.d qs _ (pr.paths.subset hp)
  have result := AtTape.steps nd law size read sound.panels (pr.legal all) known
    (AtTape.init ok B x Z a s) roots (sound.loaded D _) graded skew
  rw [zero_add] at result
  obtain ⟨t,W,w,h,keys,last,_⟩ := result
  rw [occupied_init,empty_union] at keys
  have ho : out = (t,W) := by
    unfold out readStack u
    rw [← keys,tips_occupied,symmDiff_symmDiff_cancel_left,mask_output last h.old]
  rw [ho]
  exact ⟨pr.visits.trans visits,pr.limit,w,h.run,fun hl => (lt hl).elim⟩

end

/-- All code downstream of the sweep reads its actual pivot count. -/
def applyPass (p : Logged.Pass n r) (k : ℕ) : Logged.Outcome n r :=
  letI := p.eqR
  let u := begin p.device p.targets k p.load
  let z := p.read u.pivots u.table
  ⟨z.1,z.2,u.pivots.length,u.visits⟩

/-- Reduced certificate with visible singleton columns and an early-stop rule.
There is no rank or dimension assumption on the incidence matrix. -/
structure Correct (hZ : Completed A s Z) (a k : ℕ) (u : Logged.Outcome n r) : Prop where
  exchange : Certificate.Exchange hZ u.last u.active u.gains (Driver.dist a)
  limit : u.gains ≤ k
  done : u.gains < k → Lower A u.last (Driver.dist (a+1))

def report (k : ℕ) (u : Logged.Outcome n r) : Driver.Outcome n :=
  ⟨u.last,u.gains,decide (u.gains = k)⟩

theorem Correct.fill {u : Logged.Outcome n r} (h : Correct hZ a k u) :
    Driver.Serial.FillLaw A a k s (report k u) := by
  refine ⟨h.exchange.tight,fun e => of_decide_eq_true e,?_,?_⟩
  · exact fun e => lt_of_le_of_ne h.limit (of_decide_eq_false e)
  · exact fun e => h.done (lt_of_le_of_ne h.limit (of_decide_eq_false e))

theorem of_history [DecidableEq I] [Fintype I] [AddCommGroup E] [Module F E]
    (rd : Layers.Ready A a s) (c : Contracts B g x hZ a) (law : Law B)
    (sp : Spans g m x F) {u : Logged.Outcome n r}
    (limit : u.gains ≤ k)
    (hist : HI.Face.Stair.History B g m x Z a s u.gains u.last u.active w)
    (endAt : u.gains < k → ¬ ∃ t W v, Trial B g m x w Z a s u.last u.active t W v) :
    Correct hZ a k u := by
  obtain ⟨f,_⟩ := hist.sound rd c
  obtain ⟨walk,pivot⟩ := f.run rd
  obtain ⟨face,count⟩ := walk.endpoint rd
  obtain ⟨sub,h⟩ := (Dictionary.pivot_iff hZ).mp pivot
  have tight : Tight A s u.last u.gains (Driver.dist a) :=
    ⟨face.1,count,(Face.weight_iff count).mp face.2⟩
  refine ⟨Certificate.Exchange.of_tight hZ h sub tight,limit,?_⟩
  intro lt
  apply Lower.advance (tight.lower ⟨rd.1,rd.2⟩)
  rintro ⟨t,gain,len⟩
  obtain ⟨Y,t',v,_,trial,_⟩ := hist.detect rd c law sp gain len
  exact endAt lt ⟨t',Y,v,trial⟩

end GMP.Batch
