import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Program
import Rank2.OnlineBatch.PanelFee
import Rank2.OnlineBatch.Report

/-! Project the current numerical panel once, then run the complete stack search.
Updated masks share their original row-address dictionary. -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Rank2.Online.Batch.ProgramEC
open Large Listing
variable {d m s q n k c : ℕ} {I J C U B : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype C] [Address C] [Listing C] [DecidableEq C]
    [Fintype U] [Address U] [Listing U] [DecidableEq U] [Numbered U]
    [Fintype B] [Address B] [Listing B] [DecidableEq B]
    {P : Trial.Program d m s q n I J C U B}

theorem width_fee (C U : Type) [Address C] [Address U] [Listing C] [Listing U] :
    fee (Measure.Width C U)=fee C+2*fee U+4 := by
  change fee C+1+1+fee U+1+fee U+1 = _
  omega

@[macro_inline] def observeRaw (e : ProgramEC P k) (v : Frame m I J C U)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EC (Trial.observe P v.logical) c (fee C+2*fee U+138) := by
  unfold overhead at hc
  let h : EC (Site.current P.block v.logical.site) c 110 := by
    rw [← v.site_eq]
    exact e.block.current v.site (by omega)
  let r := rendered (C:=C) (m:=m) (c:=c) e.positive (by omega)
  rw [Trial.observe]
  refine EC.mono (a:=5+(fee C+2*fee U+5)+1+(5+(114+5+1)+1)+1) ?_ le_rfl (by omega)
  exact EC.pair (a:=5+(fee C+2*fee U+5)+1) (b:=5+(114+5+1)+1)
    (EC.seq (a:=5) (b:=fee C+2*fee U+5) (by emit_ec) r)
    (EC.pair (a:=5) (b:=114+5+1) (by emit_ec)
      (EC.pair (a:=114) (b:=5) (EC.seq (a:=3) (b:=110) (by emit_ec) h) (by emit_ec)))

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def observeExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (v : Frame m I J C U)
    (hc : k+overhead m I J C U B ≤ c)
    (height : K → ℕ) (data : Storage (Trial.Desk d m s q I J C U B) K) :=
  (observeRaw e v hc).run height data

@[noinline, nospecialize] def observeJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (v : Frame m I J C U)
    (hc : k+overhead m I J C U B ≤ c) :
    EC (Trial.observe guarded.spec v.logical) c (fee C+2*fee U+138) :=
  { run := fun height data => observeExec guarded e v hc height data
    ok := (observeRaw e v hc).ok
    same := (observeRaw e v hc).same }

@[macro_inline] def observe (e : ProgramEC P k) (v : Frame m I J C U)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EC (Trial.observe P v.logical) c (fee C+2*fee U+138) :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EC (Trial.observe g v.logical) c (fee C+2*fee U+138))
    (fun g e => observeJob g e v hc)
    (P) e

def finding (u : Files m q J B × Option (Finset (Fin m))) :=
  (u.1.logical,u.2)

private theorem windowBound {a b d e i j u v w : ℕ}
    (h : k+(16*a+16*b+16*d+16*e+64*(i+j+u+v+w)+16384) ≤ c) :
    k+6*a+6*b+4*(u+2*v+4)+2*i+4*w+2340 ≤ c := by omega

variable [Numbered B]

@[macro_inline] def performRaw (e : ProgramEC P k) (v : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EF' (Trial.perform P v.logical x.logical) finding c 76 := by
  unfold overhead at hc
  have hw : k+6*limit m+6*limit (Fintype.card B)+4*fee (Measure.Width C U)+
      2*fee I+4*fee B+2340 ≤ c := by rw [width_fee];exact windowBound hc
  let h : EF' (Site.search P.block P.kernels v.logical.site P.batches
      v.logical.p x.logical.marks (Measure.Width C U) x.logical.masks)
      logView c 32 := by
    rw [← v.site_eq]
    exact e.levels.search (c:=c) e.block v.site e.blocks v.groups
      (Reader.fromSlots x.marks) (Measure.Width C U) x.masks e.nonempty hw
  let r := h.fixed (f:=Trial.watch v.logical) (g:=Trial.replaceLevels v.logical)
    (b:=9) (d:=29) (by emit_ec) (by emit_ec)
  rw [Trial.perform]
  exact (r.map (out:=finding) (f:=fun a => (⟨x.logical.marks,a.1⟩,a.2))
    (fun a => (⟨x.marks,a.1⟩,a.2)) (fun _ => rfl)).mono (b:=76) le_rfl (by decide)

set_option maxHeartbeats 210000 in
@[noinline, nospecialize] def performExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (v : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B ≤ c)
    (height : K → ℕ) (data : Storage (Trial.Screen d m s q I J C U B v.logical) K) :=
  (performRaw e v x hc).run height data

@[noinline, nospecialize] def performJob (guarded : Guard (Trial.Program d m s q n I J C U B))
    (e : ProgramEC guarded.spec k) (v : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B ≤ c) :
    EF' (Trial.perform guarded.spec v.logical x.logical) finding c 76 :=
  { run := fun height data => performExec guarded e v x hc height data
    ok := (performRaw e v x hc).ok
    same := (performRaw e v x hc).same }

@[macro_inline] def perform (e : ProgramEC P k) (v : Frame m I J C U) (x : Files m q J B)
    (hc : k+overhead m I J C U B ≤ c := by decide) :
    EF' (Trial.perform P v.logical x.logical) finding c 76 :=
  Guard.call (P:=fun g : Trial.Program d m s q n I J C U B =>
      ProgramEC g k → EF' (Trial.perform g v.logical x.logical) finding c 76)
    (fun g e => performJob g e v x hc)
    (P) e

end Rank2.Online.Batch.ProgramEC
