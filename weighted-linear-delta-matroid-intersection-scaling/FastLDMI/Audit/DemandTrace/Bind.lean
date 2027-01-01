import FastLDMI.Audit.DemandTrace.Model

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor Global.Finder HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} {n : ℕ} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

variable {c : Device T I K n}

theorem units_append (c : Device T I K n) (p q : Path T I K) :
    units c (p ++ q) = units c p + units c q := by simp [units]

theorem units_basic (c : Device T I K n) (l : List Steps.Event) :
    units c (basic l) = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change 1 + units c (basic l) = _
    rw [ih,List.length_cons,Nat.add_comm]

structure Report (c : Device T I K n) {A : Type} (p : Pulse A) where
  run : Run T I K A
  ok : Exact c run p

def localStep (c : Device T I K n) {p : Pulse A} (a : Replay p) : Report c p :=
  ⟨⟨a.act.value,basic a.act.events⟩,a.ok.1,(units_basic c _).trans a.ok.2⟩

def plan (c : Device T I K n) : Report c c.rig.plan :=
  ⟨⟨c.rig.plan.val,[.plan]⟩,rfl,Nat.add_zero _⟩

def form (c : Device T I K n) (m : Axes T I → Axes T I) (X : Store (Axes T I) K)
    (A : Square T I K) (z : Axes T I → Spoke.Cell (Axes T I) K) (g : ℕ) :
    Report c (Platter.Concrete.form c.settings m X A z g) :=
  ⟨⟨(Platter.Concrete.form c.settings m X A z g).val,[.form m X A z g]⟩,rfl,Nat.add_zero _⟩

def batch (c : Device T I K n) (s : Slots (Axes T I)) (H : Finset (Axes T I))
    (x : Arg T I K) : Report c (dispatch c s H x) :=
  ⟨⟨(dispatch c s H x).val,[.routine s H x]⟩,rfl,Nat.add_zero _⟩

/-- In particular the user of a subroutine sees the actual value
it returned. The following one-slot store retains that result. -/
def chain {p : Pulse A} {f : A → Pulse B}
    (a : Report c p) (b : ∀ x, Report c (f x)) : Report c (p >>= f) :=
  let z := b a.run.value
  ⟨⟨z.run.value,a.run.path ++ basic [.store] ++ z.run.path⟩,
    z.ok.1.trans (congrArg (fun x => (f x).val) a.ok.1),by
      have t := z.ok.2.trans (congrArg (fun x => (f x).time) a.ok.1)
      simp only [units_append,units_basic,a.ok.2,t,List.length_cons,List.length_nil,
        Pulse.bind_time]⟩

def after {p : Pulse A} {f : A → Pulse B}
    (a : Replay p) (b : ∀ x, Report c (f x)) : Report c (p >>= f) :=
  chain (localStep c a) b

def choose (p : Option A) {f : Unit → Pulse B} {g : A → Pulse B}
    (miss : ∀ u, Report c (f u)) (hit : ∀ a, Report c (g a)) :
    Report c (Pulse.cases p f g) :=
  let w := match p with
    | none => (miss ()).run
    | some x => (hit x).run
  ⟨⟨w.value,basic [.tag,.branch,.load] ++ w.path⟩,by
    cases p with
    | none =>
      refine ⟨(miss ()).ok.1,?_⟩
      simp [w,units_append,units_basic,(miss ()).ok.2,Pulse.cases]
    | some x =>
      refine ⟨(hit x).ok.1,?_⟩
      simp [w,units_append,units_basic,(hit x).ok.2,Pulse.cases]⟩

end
end FastLDMI.Audit.DemandTrace
