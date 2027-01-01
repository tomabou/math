import FastLDMI.Audit.Peak.Sensor

/-! # Dispatch to the actual blend only for a successful pivot scan -/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I} {x y : I → K}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

variable (w : Zone I X K) (l : Mini I K) (old fresh : I → K)

def turn (ls : List I) : Evaluation (Option (I × (I → K))) :=
  let s := examine w l old ls
  match s.value.1 with
  | none => ⟨none,s.events ++ [.tag,.branch,.literal]⟩
  | some k =>
    let r := blend (.diagonal w.H w.matrix l.j) (.direct s.value.2) fresh k ls
    ⟨some (k,r.value),s.events ++
      [.tag,.branch,.load,.load,.load,.load,.jump] ++ r.events ++ [.store,.store,.jump]⟩

theorem turn_ok :
    let f := turn w l old fresh (entries w.plan.row w.H)
    let x := localClear w.H l
    let v := rankProbe w.plan.row w.H x.value (w.diag l.j)
    f.value.map Prod.fst = v.value ∧
      (∀ k z, f.value = some (k,z) → k ∈ w.H ∧
        Agrees w.H z (localBlend w.H (w.diag l.j) x.value k).value) ∧
      f.events.length ≤ callWith 2+x.cost+callWith 4+v.cost +
        match v.value with
        | none => 0
        | some k => callWith 4+(localBlend w.H (w.diag l.j) x.value k).cost := by
  obtain ⟨v,a,c⟩ := examine_ok w l old
  simp only [turn,v]
  cases h : (rankProbe w.plan.row w.H (localClear w.H l).value (w.diag l.j)).value with
  | none =>
    refine ⟨rfl,by simp,?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  | some k =>
    have kh : k ∈ w.H := probe_here (o:=w.plan.row) (x:=(localClear w.H l).value) (y:=w.diag l.j) (by rw [←rankProbe_ok]; exact h)
    have b := blend_ok (.diagonal w.H w.matrix l.j)
      (.direct (examine w l old (entries w.plan.row w.H)).value.2)
      fresh w.plan.row w.H k
    refine ⟨rfl,?_,?_⟩
    · rintro i z e
      cases Option.some.inj e
      refine ⟨kh,?_⟩
      intro j m
      exact (b.read j m).trans (((Agrees.refl _ (w.diag l.j)).later a kh) j m)
    · have d := b.2
      change _ ≤ (localBlend w.H (w.diag l.j) (localClear w.H l).value k).cost at d
      simp only [List.length_append,List.length_cons,List.length_nil]
      have nine : callWith 4 = 9 := rfl
      omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
