import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.ClaimChart
import Rank2.OnlineBatch.TrialRun

/-! Index charts by the arithmetic decoder on the disjoint union.
The number of charts is computed from the dimensions, independently
of any set enumeration. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192
namespace Rank2.Online.Batch
open Large Large.Batch Listing Polynomial

structure Factory (d m r : ℕ) where
  {G : ℕ}
  {R : ℕ[X]}
  {Z : ℕ[X]}
  resource : Resources d m r G R Z

variable {d m r G k c : ℕ} {R Z : ℕ[X]} {u : Resources d m r G R Z}

structure FactoryEC (u : Resources d m r G R Z) (k : ℕ) where
  gear : HardwareEC u.core k
  shared : ∀ m n, EC (u.shared.align m n) 8192 128
  enough : 64 ≤ k

namespace FactoryEC

@[macro_inline] def full (_e : FactoryEC u k) : SchemeEC u.full :=
  inlineScheme u.core.square u.core.eliminate u.core.enough (k:=3201) (z:=7203)
    (by decide) (by decide)

theorem admissible (hc : allowance m r k ≤ c) :
    Registered.charge r+8192 ≤ c := by
  have ht := limit_mono (show bands r ≤ bands r*2 by omega)
  unfold allowance at hc
  change 6*limit (bands r)+64+8192 ≤ c
  omega

def number (n : ℕ) (h : n=Fintype.card (Checks r)) (i : Fin n) : Checks r :=
  Numbered.code.symm ⟨i.val,i.isLt.trans_eq (h.trans Numbered.size_card.symm)⟩

variable {N w H D : ℕ} {v : Scheme N w H D}

@[macro_inline] def tableAtRaw (f : SchemeEC v) (t : Registered m r)
    (n : ℕ) (h : n=Fintype.card (Checks r))
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c) :
    EC (Code.tab (A:=Meeting.Input m I J Y) fun i => Absolute.applyAt t.logical.W
      (Requests.request v t.logical I J Y (number n h i))) c 2 := by
  have hu := admissible hc
  exact EC.tab (a:=Registered.charge r+401+17) (fun i =>
    absolute t.marks.support
      (f.singleChart t I J Y (number n h i) hi hf (by omega)) (by omega))
    (by change _+1+1 ≤ c;omega)

set_option maxHeartbeats 260000 in
@[noinline, nospecialize] def tableAtExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (t : Registered m r)
    (n : ℕ) (h : n=Fintype.card (Checks r))
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c)
    (height : K → ℕ) (data : Storage (Meeting.Input m I J Y) K) :=
  (tableAtRaw f t n h I J Y hi hf hc).run height data

@[noinline, nospecialize] def tableAtJob (guarded : Guard (Kernel))
    (f : SchemeEC guarded.spec.scheme) (t : Registered m r)
    (n : ℕ) (h : n=Fintype.card (Checks r))
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c) :
    EC (Code.tab (A:=Meeting.Input m I J Y) fun i => Absolute.applyAt t.logical.W
      (Requests.request guarded.spec.scheme t.logical I J Y (number n h i))) c 2 :=
  { run := fun height data => tableAtExec guarded f t n h I J Y hi hf hc height data
    ok := (tableAtRaw f t n h I J Y hi hf hc).ok
    same := (tableAtRaw f t n h I J Y hi hf hc).same }

@[macro_inline] def tableAt (f : SchemeEC v) (t : Registered m r)
    (n : ℕ) (h : n=Fintype.card (Checks r))
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c) :
    EC (Code.tab (A:=Meeting.Input m I J Y) fun i => Absolute.applyAt t.logical.W
      (Requests.request v t.logical I J Y (number n h i))) c 2 :=
  Guard.call (P:=fun g : Kernel =>
      SchemeEC g.scheme → EC (Code.tab (A:=Meeting.Input m I J Y) fun i => Absolute.applyAt t.logical.W
      (Requests.request g.scheme t.logical I J Y (number n h i))) c 2)
    (fun g f => tableAtJob g f t n h I J Y hi hf hc)
    (Kernel.mk v) f

@[macro_inline] def meetRaw (e : FactoryEC u k) (t : Registered m r)
    (n : ℕ) (h : n=Fintype.card (Checks r))
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c) :
    EC (Meeting.meet u t.logical I J Y) c 135 := by
  have hu := admissible hc
  let ep := tableAt e.full t n h I J Y hi hf hc
  let g := (EC.fst.pair (EC.snd.seq ep)).seq ((e.shared m n).mono (by omega) le_rfl)
  exact g.adjust (by subst n; rfl)

set_option maxHeartbeats 400000 in
@[noinline, nospecialize] def meetExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Registered m r)
    (n : ℕ) (h : n=Fintype.card (Checks r))
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c)
    (height : K → ℕ) (data : Storage (Meeting.In d m I J Y) K) :=
  (meetRaw e t n h I J Y hi hf hc).run height data

@[noinline, nospecialize] def meetJob (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Registered m r)
    (n : ℕ) (h : n=Fintype.card (Checks r))
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c) :
    EC (Meeting.meet guarded.spec.resource t.logical I J Y) c 135 :=
  { run := fun height data => meetExec guarded e t n h I J Y hi hf hc height data
    ok := (meetRaw e t n h I J Y hi hf hc).ok
    same := (meetRaw e t n h I J Y hi hf hc).same }

@[macro_inline] def meet (e : FactoryEC u k) (t : Registered m r)
    (n : ℕ) (h : n=Fintype.card (Checks r))
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c) :
    EC (Meeting.meet u t.logical I J Y) c 135 :=
  Guard.call (P:=fun g : Factory d m r =>
      FactoryEC g.resource k → EC (Meeting.meet g.resource t.logical I J Y) c 135)
    (fun g e => meetJob g e t n h I J Y hi hf hc)
    (Factory.mk u) e

@[macro_inline] def publishRaw (e : FactoryEC u k) (t : Registered m r)
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c) :
    EC (Meeting.write u t.logical I J Y) c 147 := by
  have hu := admissible hc
  let y := e.meet t (Numbered.size (Checks r)) Numbered.size_card I J Y hi hf hc
  exact ((EC.snd.seq EC.fst).pair y).seq (overlay t.marks.support (by omega))

set_option maxHeartbeats 400000 in
@[noinline, nospecialize] def publishExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Registered m r)
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c)
    (height : K → ℕ) (data : Storage (Meeting.In d m I J Y) K) :=
  (publishRaw e t I J Y hi hf hc).run height data

@[noinline, nospecialize] def publishJob (guarded : Guard (Factory d m r))
    (e : FactoryEC guarded.spec.resource k) (t : Registered m r)
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c) :
    EC (Meeting.write guarded.spec.resource t.logical I J Y) c 147 :=
  { run := fun height data => publishExec guarded e t I J Y hi hf hc height data
    ok := (publishRaw e t I J Y hi hf hc).ok
    same := (publishRaw e t I J Y hi hf hc).same }

@[macro_inline] def publish (e : FactoryEC u k) (t : Registered m r)
    (I J Y : Type) [Fintype I] [Address I] [Listing I] [Fintype Y] [Address Y] [Listing Y]
    (hi : fee I ≤ 3) (hf : fee I+fee Y ≤ 6) (hc : allowance m r k ≤ c) :
    EC (Meeting.write u t.logical I J Y) c 147 :=
  Guard.call (P:=fun g : Factory d m r =>
      FactoryEC g.resource k → EC (Meeting.write g.resource t.logical I J Y) c 147)
    (fun g e => publishJob g e t I J Y hi hf hc)
    (Factory.mk u) e

end FactoryEC
end Rank2.Online.Batch
