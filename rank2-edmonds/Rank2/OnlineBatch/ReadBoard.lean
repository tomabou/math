import Rank2.OnlineBatch.Bitmap

/-! Reading a complete request table. The construction of a
consecutive block is charged to the bitmap made for that block. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing Trial.Request
variable {I J C U B : Type} {A : Wire} {m n d q s k c h : ℕ}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype B] [Address B] [Listing B] [DecidableEq B] [Fintype C]

@[noinline, nospecialize] def decode (m : ℕ) (I : Type)
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    (hc : fee I+14 ≤ c := by decide) :
    EF (Trial.Request.decode m I) c (fee I+19) := by
  have h : fee (AddrSet (Line m) I) = 3+(fee I+3+1)+1 := rfl
  unfold Trial.Request.decode
  exact (EF'.bind (view:=id) (EF.extractSet EC.fst (by change 1+3+4 ≤ c;omega))
    (fun R => (EF.extractSet EC.snd (by omega)).map (fun t => (R,t)) (fun _ => rfl))).mono
    le_rfl (by change 6+(2+fee (AddrSet (Line m) I)+1+1)+1 ≤ _;omega)

namespace Frame

@[macro_inline] def one {b : Batches m B h} (v : Frame m I J C U) (e : BlocksEC b) (j : B)
    (hc : limit m+fee I+18 ≤ c := by decide) :
    EF (Trial.Request.one (W:=A) b v.logical j) c (3*fee I+56) := by
  let w := decode (c:=c-1) m I (by omega)
  refine EF'.mono (c:=c-1+1) (a:=fee I+13+(fee I+14)+1+1+(fee I+19)+1+1+2+1+1+1)
    ?_ (by omega) (by omega)
  unfold Trial.Request.one
  refine EF'.prepareEq (view:=id) (fun _ => e.block j) (e.value j) (e.work j) (e.peak j)
    ?_ ?_
  · intro D hD
    rw [← hD]
    exact w.runOn ((v.bitmap D (by omega)).seq (v.compute (by omega)))
  refine Toll.weaken (Toll.runOn w.passes (AtLeast.seq (AtLeast.none _)
    (AtLeast.pair (AtLeast.tab _) (AtLeast.none _)))) ?_
  rw [line_size];omega

end Frame

structure Queries (m : ℕ) (I B : Type) [Fintype B] where
  rows : Reader B (Finset (Line m))
  registers : Reader B (Finset (AddrSet (Line m) I))

def Queries.logical (v : Queries m I B) : Trial.Request m I B := ⟨v.rows.view,v.registers.view⟩

variable [Fintype U] [Fintype J] [Address J] [Address C] [Address U]
    {P : Trial.Program d m s q n I J C U B}

@[macro_inline] def ProgramEC.requests (e : ProgramEC P k) (v : Frame m I J C U)
    (hc : limit m+3*fee I+2*fee B+64 ≤ c := by decide) :
    EF' (Trial.Request.readAll (W:=A) P v.logical) Queries.logical c (2*fee B+6) := by
  unfold Trial.Request.readAll
  let t := EF.everyConst (p:=Trial.Request.one (W:=A) P.batches v.logical)
    (a:=3*fee I+56) (c:=c) (∅,∅)
    (fun i => v.one e.blocks i (by omega)) (by omega)
  refine EF'.mono (a:=1+fee B+1+(fee B+1+1)+1+1) ?_ le_rfl (by omega)
  exact (t.map (out:=Queries.logical)
    (f:=fun a => ⟨fun j => (a j).1,fun j => (a j).2⟩)
    (fun x => ⟨Reader.projected x Prod.fst,Reader.projected x Prod.snd⟩)
    (fun _ => rfl))

end Rank2.Online.Batch
