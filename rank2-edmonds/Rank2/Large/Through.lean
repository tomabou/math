import Rank2.Large.Seed

/-! Passing the measured endpoint and the current chart down to the
next level while retaining both the head tape and the incoming job. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Scheme Reporter LevelKernels Layers Bank

variable {d m s n w h : ℕ} {I J K O T B : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {α : Site m I J} {x : Snapshot α K} {z : Fin d → K}
  {P : Matrix (Line m) (Line m) K} {L : Matrix O (Line m) K} {A : Matrix Unit (Line m) K}
  {r t : Shelf B T K m s} {v v' : Layers B T K m s n} {a : Answer m}

abbrev Gate (α : Site m I J) (d s : ℕ) (B T O : Type) (n : ℕ) :=
  Both (Tape B T m s n) (α.Job d O)
abbrev Arrival (B T : Type) (m s n : ℕ) := Both (Tape B T m s n) (LineRow m)
abbrev Notes (B : Type) (m n : ℕ) := MasksAt B m n × Answer m
abbrev Passage (α : Site m I J) (d s : ℕ) (B T O : Type) (n : ℕ) :=
  Flow (α.Gate d s B T O n) (Arrival B T m s n) (Notes B m n)

def front (n : ℕ) (f : Flow (α.Lineup d s B T O) (α.Lineup d s B T O) (BatchStatus B m O)) :
    Flow (α.Gate d s B T O (n+1)) (α.Gate d s B T O (n+1)) (BatchStatus B m O) :=
  f.withData (.pair (.seq .fst .fst) .snd)
    fun _ => .pair (.pair (.seq .snd .fst) (.seq .fst (.seq .fst .snd))) (.seq .snd .snd)

theorem front_ok {f : Flow (α.Lineup d s B T O) (α.Lineup d s B T O) (BatchStatus B m O)}
    {y : BatchStatus B m O}
    (hf : Flow.Holds f (height g) (r.tape,x.job L z P) (t.tape,x.job L z P) y w h)
    (v : Layers B T K m s n) :
    Flow.Holds (front n f) (height g)
      (tape (Series.cons r v),x.job L z P) (tape (Series.cons t v),x.job L z P) y w h := by
  have hh : Meets ((Code.pair (.seq .fst .fst) .snd :
      Code (α.Gate d s B T O (n+1)) (α.Lineup d s B T O)).run (height g)
        (tape (Series.cons r v),x.job L z P)) (r.tape,x.job L z P) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (hf.withData (g := fun _ =>
    .pair (.pair (.seq .snd .fst) (.seq .fst (.seq .fst .snd))) (.seq .snd .snd)) hh
    (k := 0) (c := 0) (z := (tape (Series.cons t v),x.job L z P)) ⟨rfl,le_rfl,le_rfl⟩).weaken
    (w' := w) (b' := h) (by omega) (by omega)

def descend : Code (α.Gate d s B T O (n+1)) (α.Gate d s B T O n) :=
  .pair (.seq .fst .snd)
    (.pair (.seq .snd .fst)
      (.pair (.seq .snd (.seq .snd .fst))
        (.pair (.seq .snd (.seq .snd (.seq .snd .fst))) (.seq .fst (.seq .fst .snd)))))

def returnTo : Code (Both (α.Gate d s B T O (n+1)) (Arrival B T m s n))
    (Both (Tape B T m s (n+1)) (α.Replay d O)) :=
  .pair (.pair (.seq .fst (.seq .fst .fst)) (.seq .snd .fst))
    (.pair (.seq .fst .snd) (.seq .snd .snd))

def through (f : α.Passage d s B T O n) :
    Flow (α.Gate d s B T O (n+1))
      (Both (Tape B T m s (n+1)) (α.Replay d O)) (Notes B m n) :=
  f.withData descend (fun _ => returnTo)

theorem through_ok {f : α.Passage d s B T O n}
    (hf : Flow.Holds f (height g)
      (tape v,x.job L z t.chart) (tape v',A) (masks v',a) w h)
    (P : Matrix (Line m) (Line m) K) :
    Flow.Holds (through f) (height g) (tape (Series.cons t v),x.job L z P)
      (tape (Series.cons t v'),x.job L z P,A) (masks v',a) w h := by
  have hh : Meets ((descend : Code (α.Gate d s B T O (n+1)) _).run (height g)
      (tape (Series.cons t v),x.job L z P)) (tape v,x.job L z t.chart) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  exact (hf.withData (g := fun _ => returnTo) hh (k := 0) (c := 0)
    (z := (tape (Series.cons t v'),x.job L z P,A)) ⟨rfl,le_rfl,le_rfl⟩).weaken
    (w' := w) (b' := h) (by omega) (by omega)

end Rank2.Large.Site
