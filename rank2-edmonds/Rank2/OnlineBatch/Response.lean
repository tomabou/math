import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Corrections
import Rank2.OnlineBatch.Watch

/-! A successful compact search supplies a displacement and writes it into the
live point. The optional coordinate set travels with the numerical registers. -/
set_option autoImplicit false
set_option maxRecDepth 16000
namespace Rank2.Online.Batch.ProgramEC
open Large Listing
variable {d m s q n k c : ℕ} {I J C U B : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype C] [Address C] [Listing C] [DecidableEq C]
    [Fintype U] [Address U] [Listing U] [DecidableEq U] [Numbered U]
    [Fintype B] [Address B] [Listing B] [DecidableEq B]
    {P : Trial.Program d m s q n I J C U B}

private theorem localCost {a b d e i j u v w : ℕ}
    (h : k+(16*a+16*b+16*d+16*e+64*(i+j+u+v+w)+16384) ≤ c) :
    k+2*a+(u+2*v+4)+3*j+8193 ≤ c := by
  linarith only [h,Nat.zero_le a,Nat.zero_le b,Nat.zero_le d,Nat.zero_le e,
    Nat.zero_le i,Nat.zero_le j,Nat.zero_le u,Nat.zero_le v,Nat.zero_le w]

@[macro_inline] def updatePointRaw (e : ProgramEC P k)
    (v : Frame m I J C U) (S : Finset (Fin m))
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EC (Trial.updatePoint P v.logical S) c (2*fee C+4*fee U+fee J+580) := by
  unfold overhead at hc
  have hw : k+2*limit m+fee (Measure.Width C U)+3*fee J+8193 ≤ c := by
    rw [width_fee]
    exact localCost hc
  let t : EC (Site.obtainPoint (s:=s) (O:=Measure.Width C U) P.block P.aligner
      P.kernels.tester v.logical.site S) c (2*fee (Measure.Width C U)+fee J+477) := by
    rw [← v.site_eq]
    exact e.levels.test.obtain e.align e.block v.site S hw
  let a : EC (Trial.inputs (d:=d) (s:=s) (q:=q) (B:=B) v.logical) c 27 := by emit_ec
  let b : EC (Trial.insertPoint (d:=d) (s:=s) (q:=q) (B:=B) v.logical) c 25 := by emit_ec
  let y : EC (Code.seq .fst (.seq .fst (.seq .fst .snd)) :
      Code (Trial.Screen d m s q I J C U B v.logical) (Point m)) c 7 := by emit_ec
  let r := (y.pair (a.seq t)).seq
    (Batch.set S (by omega))
  rw [Trial.updatePoint]
  exact (r.keep b).mono le_rfl (by rw [width_fee];omega)

set_option maxHeartbeats 104000 in
@[noinline, nospecialize] def updatePointExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k)
    (v : Frame m I J C U) (S : Finset (Fin m))
    (hc : k+overhead m I J C U B ≤ c)
    (height : K → ℕ) (data : Storage (Trial.Screen d m s q I J C U B v.logical) K) :=
  (updatePointRaw e v S hc).run height data

@[noinline, nospecialize] def updatePointJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k)
    (v : Frame m I J C U) (S : Finset (Fin m))
    (hc : k+overhead m I J C U B ≤ c) :
    EC (Trial.updatePoint guarded.spec v.logical S) c (2*fee C+4*fee U+fee J+580) :=
  { run := fun height data => updatePointExec guarded e v S hc height data
    ok := (updatePointRaw e v S hc).ok
    same := (updatePointRaw e v S hc).same }

@[macro_inline] def updatePoint (e : ProgramEC P k)
    (v : Frame m I J C U) (S : Finset (Fin m))
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EC (Trial.updatePoint P v.logical S) c (2*fee C+4*fee U+fee J+580) :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EC (Trial.updatePoint g v.logical S) c (2*fee C+4*fee U+fee J+580))
    (fun g e => updatePointJob g e v S hc)
    (P) e

@[macro_inline] def respondRaw (e : ProgramEC P k)
    (v : Frame m I J C U) (o : Option (Finset (Fin m)))
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EF (Trial.respond P v.logical o) c (2*fee C+4*fee U+fee J+604) := by
  cases o with
  | none =>
    rw [Trial.respond]
    exact (EF.exec EC.fst none).mono le_rfl (by omega)
  | some S =>
    rw [Trial.respond]
    have h := hc
    unfold overhead at h
    let y := EF.union (A:=Trial.Screen d m s q I J C U B v.logical) (c:=c)
      v.W S (by change 1+4 ≤ c;omega)
    let g := y.bind (out:=id) (f:=fun T => Flow.exec (Trial.updatePoint P v.logical S) T)
      (fun T => EF.exec (e.updatePoint v S hc) T)
    exact (g.map (out:=id) (f:=some) some (fun _ => rfl)).mono le_rfl
      (by simp only [Auto.feeFin];omega)

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def respondExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k)
    (v : Frame m I J C U) (o : Option (Finset (Fin m)))
    (hc : k+overhead m I J C U B ≤ c)
    (height : K → ℕ) (data : Storage (Trial.Screen d m s q I J C U B v.logical) K) :=
  (respondRaw e v o hc).run height data

@[noinline, nospecialize] def respondJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k)
    (v : Frame m I J C U) (o : Option (Finset (Fin m)))
    (hc : k+overhead m I J C U B ≤ c) :
    EF (Trial.respond guarded.spec v.logical o) c (2*fee C+4*fee U+fee J+604) :=
  { run := fun height data => respondExec guarded e v o hc height data
    ok := (respondRaw e v o hc).ok
    same := (respondRaw e v o hc).same }

@[macro_inline] def respond (e : ProgramEC P k)
    (v : Frame m I J C U) (o : Option (Finset (Fin m)))
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EF (Trial.respond P v.logical o) c (2*fee C+4*fee U+fee J+604) :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EF (Trial.respond g v.logical o) c (2*fee C+4*fee U+fee J+604))
    (fun g e => respondJob g e v o hc)
    (P) e

end Rank2.Online.Batch.ProgramEC
