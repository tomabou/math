import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Launch
import Rank2.OnlineBatch.Motion

/-! Each numerical shift updates the two endpoint quotients, both
bucket arrays, the district table and the live true-row panel. The
coordinates of the new frame are formed once and shared. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.ProgramEC
open Large Listing
variable {d m s q n k c : ℕ} {I J C U B : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype C] [Address C] [Listing C] [DecidableEq C]
    [Fintype U] [Address U] [Listing U] [DecidableEq U] [Numbered U]
    [Fintype B] [Address B] [Listing B] [DecidableEq B]
    {P : Trial.Program d m s q n I J C U B}

@[macro_inline] def advanceAt (e : ProgramEC P k) (L : Badge m C) (v : Frame m I J C U)
    (W : Finset (Fin m)) (V : Finset (Line m)) (hV : V=coords W)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EF' (Trial.Control.advance P L.logical v.logical W) Frame.logical c
      (2*fee C+2*fee U+280) := by
  unfold overhead at hc
  let a := k+2*fee I+2*fee J+80
  have h : fee (Line m)=3 := rfl
  let l := augmentAll (e.left.mono (show k ≤ a by unfold a;omega) le_rfl)
    v.lines V v.Y (by unfold a;omega)
  let r := augmentAll (e.right.mono (show k ≤ a by unfold a;omega) le_rfl)
    v.lines V v.Z (by unfold a;omega)
  let z := v.groups.guideBy e.repetitions e.repetitions_eq (c:=c) e.keys L.signs v.pivots v.lines V e.positive
    (by rw [Fintype.card_fin];change _+_+2*1+_+_+_+128 ≤ c;omega)
  have hg : fee (Fin m)=1 := rfl
  let t := extend (c:=c) v.lines V v.panel (by omega)
  let a₁ := EF'.bundle (l.mono (show _ ≤ c by unfold updateFee a;omega) le_rfl)
    (r.mono (show _ ≤ c by unfold updateFee a;omega) le_rfl)
  let a₂ := EF'.bundle z t
  let g := EF'.couple (w:=Frame.logical (I:=I) (J:=J))
    (f:=fun a j => ⟨W,a.1,a.2,j.1.2,j.1.1,j.2⟩) a₁ a₂
    (fun a j => ⟨W,V,hV,a.1,a.2,j.1.2,j.1.1,j.2⟩) (fun _ _ => rfl)
  dsimp only [Trial.Control.advance]
  rw [← v.site_eq,← hV,← e.keys_eq]
  exact g.mono le_rfl (by omega)

@[macro_inline] def advanceRaw (e : ProgramEC P k) (L : Badge m C) (v : Frame m I J C U)
    (W : Finset (Fin m)) (hc : k+overhead m I J C U B+1 ≤ c := by decide) :
    EF' (Trial.Control.advance P L.logical v.logical W) Frame.logical c
      (2*fee C+2*fee U+282) := by
  refine EF'.mono (c:=c-1+1) (a:=2*fee C+2*fee U+280+1+1) ?_ (by omega) le_rfl
  refine EF'.preparePaid (fun _ => Batch.rows W) (rows_eq W)
    ((Nat.le_add_right _ 32).trans (rows_work W)) (rows_peak W)
    (fun V hV => e.advanceAt L v W V hV (by omega)) ?_
  dsimp only [Trial.Control.advance]
  refine AtLeast.weaken (m:=Fintype.card (Line m)+Fintype.card (Line m)) ?_
    ((Finset.card_le_univ _).trans (Nat.le_add_right ..))
  rw [Flow.couple]
  refine Toll.prefix (Toll.left (Toll.couple ?_ ?_ Prod.mk) _)
  · exact augment_price e.left _ _ _
  exact augment_price e.right _ _ _

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def advanceExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C) (v : Frame m I J C U)
    (W : Finset (Fin m)) (hc : k+overhead m I J C U B+1 ≤ c)
    (height : K → ℕ) (data : Storage (Trial.Control.Tape m s I J C U) K) :=
  (advanceRaw e L v W hc).run height data

@[noinline, nospecialize] def advanceJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C) (v : Frame m I J C U)
    (W : Finset (Fin m)) (hc : k+overhead m I J C U B+1 ≤ c) :
    EF' (Trial.Control.advance guarded.spec L.logical v.logical W) Frame.logical c
      (2*fee C+2*fee U+282) :=
  { run := fun height data => advanceExec guarded e L v W hc height data
    ok := (advanceRaw e L v W hc).ok
    same := (advanceRaw e L v W hc).same }

@[macro_inline] def advance (e : ProgramEC P k) (L : Badge m C) (v : Frame m I J C U)
    (W : Finset (Fin m)) (hc : k+overhead m I J C U B+1 ≤ c := by decide) :
    EF' (Trial.Control.advance P L.logical v.logical W) Frame.logical c
      (2*fee C+2*fee U+282) :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EF' (Trial.Control.advance g L.logical v.logical W) Frame.logical c
      (2*fee C+2*fee U+282))
    (fun g e => advanceJob g e L v W hc)
    (P) e

@[macro_inline] def restartRaw (e : ProgramEC P k) (v : Frame m I J C U) (i : Fin n)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EF' (Trial.Control.restart P v.logical i) Frame.logical c (6*fee U+8*fee I+80) := by
  unfold overhead at hc
  let z := e.full.start (c:=c) e.chunks i v.lines e.rows e.positive (by omega)
  rw [Trial.Control.restart,← v.site_eq,← e.chunks_eq]
  let a := z.fixed (f:=.fst)
    (g:=.pair (.seq .fst (.seq .snd .fst))
      (.pair (.seq .fst (.seq .snd (.seq .snd .fst))) .snd))
    (A:=Mat I (Line m)) (W:=Both (Mat I (Line m)) (Trial.Control.Tape m s I J C U))
    EC.fst (b:=1) (d:=15) (by emit_ec)
  exact (a.map (out:=Frame.logical)
    (f:=fun J => {v.logical with panel:=J})
    (fun J => {v with panel:=J}) (fun _ => rfl)).mono le_rfl (by omega)

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def restartExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (v : Frame m I J C U) (i : Fin n)
    (hc : k+overhead m I J C U B ≤ c)
    (height : K → ℕ) (data : Storage (Both (Mat I (Line m)) (Trial.Control.Tape m s I J C U)) K) :=
  (restartRaw e v i hc).run height data

@[noinline, nospecialize] def restartJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (v : Frame m I J C U) (i : Fin n)
    (hc : k+overhead m I J C U B ≤ c) :
    EF' (Trial.Control.restart guarded.spec v.logical i) Frame.logical c (6*fee U+8*fee I+80) :=
  { run := fun height data => restartExec guarded e v i hc height data
    ok := (restartRaw e v i hc).ok
    same := (restartRaw e v i hc).same }

@[macro_inline] def restart (e : ProgramEC P k) (v : Frame m I J C U) (i : Fin n)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EF' (Trial.Control.restart P v.logical i) Frame.logical c (6*fee U+8*fee I+80) :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EF' (Trial.Control.restart g v.logical i) Frame.logical c (6*fee U+8*fee I+80))
    (fun g e => restartJob g e v i hc)
    (P) e

end Rank2.Online.Batch.ProgramEC
