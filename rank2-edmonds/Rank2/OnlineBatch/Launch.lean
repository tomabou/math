import Rank2.OnlineBatch.TrialFee
import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Physical
import Rank2.OnlineBatch.Guide
import Rank2.OnlineBatch.Program

/-! A frame starts with no shifted variable. Its partition is the
singleton partition, supplied as a constant-time reader. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {d m s q n k c : ℕ} {I J C U B : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype C] [Address C] [Listing C] [DecidableEq C]
    [Fintype U] [Address U] [Listing U] [DecidableEq U] [Numbered U]
    [Fintype B] [Address B] [Listing B] [DecidableEq B]
    {P : Trial.Program d m s q n I J C U B}

def singles (S : Finset (Fin m)) : Districts (Fin m) :=
  ⟨S,⟨fun i => .step {i} 16,fun _ => by unfold limit;dsimp only [Run.step];omega,fun _ => rfl⟩⟩

theorem empty_lines (m : ℕ) : (∅ : Finset (Line m)) = coords (∅ : Finset (Fin m)) := by
  ext i
  simp [in_coords]

namespace ProgramEC

@[macro_inline] def initialRaw (e : ProgramEC P k) (L : Badge m C) (i : Fin n)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EC (Trial.Control.initial P L.logical i) c (fee C+fee U+8*fee I+46) := by
  unfold overhead at hc
  let x := cacheInit (I:=I) (J:=Line m) (c:=c) s (by change fee I+3+12 ≤ c;omega)
  let y := cacheInit (I:=J) (J:=Line m) (c:=c) s (by change fee J+3+12 ≤ c;omega)
  let z := e.full.indexCode (I:=I) (c:=c) e.keys Prod.fst L.pieces
    (by change _+_+_+3+_+16 ≤ c;omega)
  let u := trialPart (c:=c) e.chunks i e.rows e.positive (by omega)
  rw [Trial.Control.initial,← e.keys_eq,← e.chunks_eq]
  exact (((EC.fst.seq x).pair (EC.snd.seq y)).pair
    (EC.fst.seq (z.pair u))).mono le_rfl (by omega)

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def initialExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C) (i : Fin n)
    (hc : k+overhead m I J C U B ≤ c)
    (height : K → ℕ) (data : Storage (Trial.Control.Source m I J) K) :=
  (initialRaw e L i hc).run height data

@[noinline, nospecialize] def initialJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C) (i : Fin n)
    (hc : k+overhead m I J C U B ≤ c) :
    EC (Trial.Control.initial guarded.spec L.logical i) c (fee C+fee U+8*fee I+46) :=
  { run := fun height data => initialExec guarded e L i hc height data
    ok := (initialRaw e L i hc).ok
    same := (initialRaw e L i hc).same }

@[macro_inline] def initial (e : ProgramEC P k) (L : Badge m C) (i : Fin n)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EC (Trial.Control.initial P L.logical i) c (fee C+fee U+8*fee I+46) :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EC (Trial.Control.initial g L.logical i) c (fee C+fee U+8*fee I+46))
    (fun g e => initialJob g e L i hc)
    (P) e

omit [Address C] [Address J] [Address B] [Listing I] [Listing J]
    [Listing C] [Listing U] [Listing B] [Numbered U] [DecidableEq I] [DecidableEq J]
    [DecidableEq C] [DecidableEq B] [Fintype B] in
theorem initial_time (P : Trial.Program d m s q n I J C U B) (L : Trial.Label m C) (i : Fin n) :
    AtLeast (Trial.Control.initial P L i) (Fintype.card (C × Bool)) := by
  rw [Trial.Control.initial]
  exact AtLeast.weaken (AtLeast.pair (AtLeast.none _)
    (AtLeast.seq (AtLeast.none _) (AtLeast.pair (AtLeast.tab _) (AtLeast.none _)))) (by omega)

theorem preMapped {A B D : Wire} {α β : Type} {t : Code A B} {p : Flow B D α} {f : α → β}
    (ht : AtLeast t n) : AtLeast ((p.pre t).map f).finish n :=
  Toll.prefix (f:=fun _ => p.map f) (Toll.exec () ht)

@[macro_inline] def beginControlRaw (e : ProgramEC P k) (L : Badge m C) (i : Fin n)
    (hc : k+overhead m I J C U B+fee C+5 ≤ c := by decide) :
    EF' (Trial.Control.beginAt P L.logical i) Frame.logical c
      (4*fee C+3*fee U+8*fee I+190) := by
  let r := c-(fee C+4)
  have hf : fee (C × Bool) = fee C+1+1 := rfl
  have hr : k+overhead m I J C U B ≤ r := by unfold r;omega
  have ht := hr
  unfold overhead at ht
  let t := 3*fee C+3*fee U+8*fee I+184
  refine EF'.mono (c:=r+(fee (C × Bool)+1+1)) (a:=t+(fee (C × Bool)+1+1)+1)
    ?_ (by unfold r;omega) (by unfold t;omega)
  refine EF'.preparePaid (fun _ => Slots.blank (C × Bool) (∅ : Finset U)) rfl
    (Slots.blank_work _) (Slots.blank_peak _) ?_ ?_
  · intro F hF
    let z := (singles L.support).guideBy e.repetitions e.repetitions_eq (c:=r) e.keys L.signs F ∅ ∅ e.positive
      (by rw [Fintype.card_fin];change _+_+2*1+_+_+3+128 ≤ r;omega)
    have h₁ : Slots.view id F = fun _ => ∅ := by rw [hF,Slots.view_blank];rfl
    have h₂ : (singles L.support).logical = Zones.start L.support := rfl
    rw [e.keys_eq,h₁,h₂] at z
    dsimp only [Trial.Control.beginAt,Badge.logical]
    let f := (((z.left (Mat U (Line m))).right _).pre (e.initial L i hr))
    let g := f.map (out:=Frame.logical (I:=I) (J:=J) (U:=U))
      (f:=fun p => ⟨∅,∅,∅,p.2,p.1,∅⟩)
      (fun p => ⟨∅,∅,empty_lines _,∅,∅,p.2,p.1,∅⟩)
      (fun _ => rfl)
    exact g.mono le_rfl (by
      unfold t
      simp only [Auto.feeFin,Auto.feeProd]
      omega)
  · dsimp only [Trial.Control.beginAt]
    exact preMapped (initial_time P L.logical i)

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def beginControlExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C) (i : Fin n)
    (hc : k+overhead m I J C U B+fee C+5 ≤ c)
    (height : K → ℕ) (data : Storage (Trial.Control.Source m I J) K) :=
  (beginControlRaw e L i hc).run height data

@[noinline, nospecialize] def beginControlJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (L : Badge m C) (i : Fin n)
    (hc : k+overhead m I J C U B+fee C+5 ≤ c) :
    EF' (Trial.Control.beginAt guarded.spec L.logical i) Frame.logical c
      (4*fee C+3*fee U+8*fee I+190) :=
  { run := fun height data => beginControlExec guarded e L i hc height data
    ok := (beginControlRaw e L i hc).ok
    same := (beginControlRaw e L i hc).same }

@[macro_inline] def beginControl (e : ProgramEC P k) (L : Badge m C) (i : Fin n)
    (hc : k+overhead m I J C U B+fee C+5 ≤ c := by decide) :
    EF' (Trial.Control.beginAt P L.logical i) Frame.logical c
      (4*fee C+3*fee U+8*fee I+190) :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EF' (Trial.Control.beginAt g L.logical i) Frame.logical c
      (4*fee C+3*fee U+8*fee I+190))
    (fun g e => beginControlJob g e L i hc)
    (P) e

end Rank2.Online.Batch.ProgramEC
