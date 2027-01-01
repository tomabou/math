import FastLDMI.Audit.QueryTrace.Settle
import FastLDMI.Platter.Query

namespace FastLDMI.Audit.QueryTrace
open LDMI Global Global.Finder Arbor Arms HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K V : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] [Fintype V] [DecidableEq V]

variable (tt : Axis T) (ii : Axis I) (ll : Axis (Axes T I))
    (ord : Query.Ordinary T (Axes T I) K)

/-- The single ordinary call sits between a scalar execution and a
resolution trace. Its exact return becomes the input to the latter. -/
def Performs : Scaling.Task (Input T I K) (Batch.Result T I) :=
  fun x y t =>
    let p := feed tt ll x
    ∃ a k, ord p.value a k ∧
      let q := settle tt ii ll x a
      y = q.value ∧ t = p.events.length + k + units x.2.2.1.2 q.path

theorem combined (m p z a k : ℕ) :
    7+m+11+k+(7+p+11+z+1+a+1) =
      m+k+p+z+a+(2+2+2+1+2+2+2+4+1+2+2+2+1+2+2+2+4+1+1+1) := by omega

theorem performs_iff (x : Input T I K) (y : Batch.Result T I) (total : ℕ) :
    Performs tt ii ll ord x y total ↔
      Batch.task tt ii ll ord (Platter.procedure (Platter.extract ll)) x y total := by
  unfold Performs Batch.task Platter.procedure
  simp only [(feed_exact tt ll x).1,(feed_exact tt ll x).2]
  constructor
  · rintro ⟨⟨t,d⟩,k,p,a,c⟩
    let u := Platter.extract ll (job ll x (t,d))
    obtain ⟨e,b⟩ := settle_exact tt ii ll x (t,d)
    refine ⟨t,d,k,u.val,u.time,p,⟨rfl,rfl⟩,a.trans e,?_⟩
    rw [c,b]
    exact combined ..
  rintro ⟨t,d,k,z,e,p,⟨j,f⟩,r,l⟩
  obtain ⟨a,b⟩ := settle_exact tt ii ll x (t,d)
  refine ⟨(t,d),k,p,?_,?_⟩
  · rw [r,j]
    exact a.symm
  rw [l,b,j,f]
  exact (combined ..).symm

theorem routine_iff (h : Compressed.Catalog) (n : ℕ) (s : Slots (Axes T I))
    (H : Finset (Axes T I)) (x : Input T I K) (y : Batch.Result T I) (t : ℕ) :
    Platter.routine tt ii ll h n s H x y t ↔
      Performs tt ii ll (h.task tt ll n s H) x y t :=
  (performs_iff ..).symm

end
end FastLDMI.Audit.QueryTrace
