import Rank2.UniformForest.Polls

/-! Erasure of the source test domain and the supporting depot. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {I : Type} {σ : I ↪ Fin m} {e : I → StripTest m p}
variable {A : Wire} {c : ℕ} {r : Road m} {u : Tags m p}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N : ℕ}

structure Protocol (A : Wire) (m p : ℕ) where
  I : Type
  [fin : Fintype I]
  slot : I ↪ Fin m
  jobs : I → StripTest m p
  bank : Depot A m (Channel p) Unit

attribute [instance] Protocol.fin

def Poller (b c : ℕ) (u : Tags m p) (t : Protocol A m p) :=
  Display t.bank c b → Packed t.slot t.jobs u → 256 ≤ c →
  FF' (StripTest.recover t.bank t.jobs)
    (Jobs.Batch.val (σ:=t.slot)) c (180*m+b+192)

@[noinline] def pollRun (g : Guard (Protocol A m p)) (d : Display g.spec.bank c b)
    (hu : Packed g.spec.slot g.spec.jobs u) (hc : 256 ≤ c)
    (h : K → ℕ) (x : Storage A K) := (recover d hu hc).run h x

@[noinline] def poll (b c : ℕ) (u : Tags m p) (t : Guard (Protocol A m p)) :
    Poller b c u t.spec :=
  fun d hu hc =>
    { run := pollRun t d hu hc
      ok := (recover d hu hc).ok
      same := (recover d hu hc).same }

@[macro_inline] def service [Fintype I] {D : Depot A m (Channel p) Unit}
    (d : Display D c b) (hu : Packed σ e u) (hc : 256 ≤ c) :
    FF' (StripTest.recover D e) (Jobs.Batch.val (σ:=σ)) c (180*m+b+192) :=
  Guard.call (P:=Poller b c u) (poll b c u)
    ({ I:=I,slot:=σ,jobs:=e,bank:=D } : Protocol A m p) d hu hc

end Exterior
end Rank2.UniformForest
