import Rank2.OnlineExtension.Format
import Rank2.OnlineLocal.Guard
import Rank2.Online.Stages
import Rank2.OnlineMatrix.Rate
import Rank2.OnlineMatrix.Gauss

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

open Recovery

def eraseEC (i : Fin m) : EC (erased i) 128 4 := by
  emit_ec

@[macro_inline] def trialEC (r : EC s c a) (v : EC f c 0) (hc : 128 ≤ c) (i : Fin m) :
    EC (attempt (execute s f) i) c (a+192) := by
  have x : EC (erased i) c 4 := (eraseEC i).mono hc le_rfl
  have y : EC (execute s f) c (a+96) := checkEC r v hc
  emit_ec [x,y]

theorem trialPays (i : Fin m) : EC.Pays (attempt (execute s f) i) 1 := by
  intro K _ _ h x
  simp only [attempt, Code.run, Run.bind_work, Run.pure, Run.step]
  omega

def eraseLoop (full : Bool) (q : Guard (Check d m))
    (e : ∀ i, EC (attempt q.spec i) c a) (h : ∀ i, EC.Pays (attempt q.spec i) 1) :
    EC (Code.loop (attempt q.spec) (todo full m)) (c+a+1) 1 := by
  cases full
  · rw [show todo false m = [] from rfl,Code.loop];exact EC.arg
  exact (EC.throughPaid e id h).relabel (by rw [List.ofFn_id];rfl)

@[macro_inline] def deleteEC (full : Bool) (r : EC s c a) (v : EC f c 0) (hc : 128 ≤ c) :
    EC (Code.loop (attempt (execute s f)) (todo full m)) (c+(a+192)+1) 1 :=
  Guard.call (P:=fun q : Check d m => (∀ i, EC (attempt q i) c (a+192)) →
      (∀ i, EC.Pays (attempt q i) 1) →
      EC (Code.loop (attempt q) (todo full m)) (c+(a+192)+1) 1)
    (fun q => eraseLoop full q) (execute s f) (fun i => trialEC r v hc i) trialPays

@[macro_inline] def answerEC (full : Bool) (e : EC q c b) (r : EC s c a)
    (v : EC f c 0) (hc : 128 ≤ c) :
    EC (answer full q s f) (c+(a+192)+1) (b+224) := by
  unfold answer
  refine (EC.seq ((launchEC e v hc).mono (by omega) le_rfl)
    ((deleteEC full r v hc).seq (EC.pair (.seq .snd .fst) (.seq .snd (.seq .snd .fst))))).mono
    le_rfl (by omega)

noncomputable def checkPlan (B : UniformMM.Config) (m : ℕ) : Inspect m :=
  Ordinal.inverse B (4*width m) _ _

def inspectEC (B : UniformMM.Config) (m : ℕ) (hc : 128 ≤ c) :
    EC (checkPlan B m) c 0 :=
  Ordinal.gauss B (4*width m) (by rw [Auto.feeFin]; omega)

def base (c a d m : ℕ) := c*limit (d+side m+side m+m) + a + 128

@[macro_inline] def online (full : Bool) (q s : Guard Plan) (e : BoundedExec q.spec c b)
    (r : Executes s.spec u a) (B : UniformMM.Config) (d m : ℕ) :
    EC (answer full (q.spec d (side m) (side m) m)
      (s.spec d (side m) (side m) m) (checkPlan B m))
      (base c u d m + (a+192)+1) (b+224) := by
  have ht : 128 ≤ base c u d m := by unfold base;omega
  apply answerEC full _ _ (inspectEC B m ht) ht
  · exact (e _ _ _ _).mono (by unfold base;omega) le_rfl
  · exact (r _ _ _ _).mono (by unfold base;omega) le_rfl

end Rank2.OnlineExtension
