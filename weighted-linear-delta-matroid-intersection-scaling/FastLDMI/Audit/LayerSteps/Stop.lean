import FastLDMI.Audit.LayerSteps.Log

namespace FastLDMI.Audit.LayerSteps
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V K A : Type} [DecidableEq V] [Field K] [DecidableEq K] {b : ℕ}

variable (v : Axis V) (β : MM.Bank) (h : 0 < b)

/-- Set up the tray and its mode. Link the two tape pointers after finishing it. -/
def sealTray (mode : Bool) (s : Session.Live V K) : Trace V K (Matrix V V K × Tape V K) :=
  let a := Call.finish mode s.tray
  let y := perform v β h a
  let r := headLink s
  ⟨(y.value,r.value),
    basic [.load,.load,.load,.load,.load,.load,.jump] ++ [.call a] ++
    basic r.events ++ basic [.load,.load,.allocate,.store,.store,.store,.jump]⟩

theorem sealTray_exact (mode : Bool) (s : Session.Live V K) :
    Exact v β h (sealTray v β h mode s) (ClosedCapsule.discharge mode v β h s) := by
  unfold sealTray ClosedCapsule.discharge
  simp only [Exact,units_append,units_basic,units_call,perform,List.length_cons,List.length_nil]
  exact ⟨trivial,by omega⟩

/-- The two tray modes use the same setup. Keep the tape from the first. -/
def halt (s : Spool.Twin V K) : Trace V K (Stopped V K) :=
  let a := sealTray v β h true s.contact
  let x := sealTray v β h false s.echo
  ⟨⟨a.value.1,x.value.1,a.value.2⟩,
    basic [.load,.load,.load,.load,.load,.literal,.jump] ++ a.log ++
    basic [.jump,.store,.load,.load,.load,.load,.load,.literal,.jump] ++ x.log ++
    basic [.jump,.load,.load,.load,.allocate,.store,.store,.store,.jump]⟩

theorem halt_exact (s : Spool.Twin V K) :
    Exact v β h (halt v β h s) (ClosedCapsule.stop v β h s) := by
  obtain ⟨a,c⟩ := sealTray_exact v β h true s.contact
  obtain ⟨x,d⟩ := sealTray_exact v β h false s.echo
  unfold halt ClosedCapsule.stop
  simp only [Exact,a,x,units_append,units_basic,c,d,List.length_cons,List.length_nil]
  exact ⟨trivial,by omega⟩

/-- The first three operations test for depth zero. Save two pointers to the
matrices from the halted stream and start a new stream with them. -/
def endLevel (t : Stride.Board V K) : Trace V K (Out V K) :=
  let y := halt v β h t.stream
  let p := Call.start y.value.main y.value.forms
  let j := perform v β h p
  ⟨⟨⟨t.info,j.value⟩,v.indices,.replay y.value.tape⟩,
    basic [.load,.compare,.branch,.load,.load,.load,.load,.load,.jump] ++ y.log ++
    basic [.jump,.store,.load,.load,.load,.load,.load,.store,.jump] ++ [.call p] ++
    basic [.jump,.store,.load,.load,.allocate,.store,.store,.load,
      .load,.load,.tag,.allocate,.store,.store,.store,.jump]⟩

theorem endLevel_exact (t : Stride.Board V K) (refs : List V) :
    Exact v β h (endLevel v β h t) (ClosedCapsule.bottom v β h t refs) := by
  obtain ⟨e,p⟩ := halt_exact v β h t.stream
  unfold endLevel ClosedCapsule.bottom
  simp only [Exact,e,units_append,units_basic,units_call,p,perform,List.length_cons,List.length_nil]
  exact ⟨trivial,by omega⟩

end
end FastLDMI.Audit.LayerSteps
