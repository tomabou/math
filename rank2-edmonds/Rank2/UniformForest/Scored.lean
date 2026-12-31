import Rank2.UniformForest.Pass

/-! Concrete realization at an interval boundary and correctness of
the first rebuild phase for an arbitrary panel. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {Y : Memory m p} {J : Journal Y} {S : Y.Stamps} {L : Expansion m p}
    {A : Wire} {c d : ℕ} {D : Sheet m}
variable {T : Rebuild.Task A d m p} {G : Rebuild.Kit d m}
    {I : Type} [Fintype I] {f : I → Fin p} {r : Bank A (Line m) I}
    {E : Support m} {s : Pointers E p} {x : Activation.Spots m p}
    {u : Mail m p} {law : Law J}

open Activation Rebuild
def denseDisplay (d m p : ℕ) : Display (dense d m p).depot 4096 16 :=
  Display.dense (denseDesk d m p).base (by decide)

def boundary (d : ℕ) (hk : 2 ≤ k) (hd : Describes D Y) (law : Law J) (hu : Holds J u) :
    FF' (Rebuild.shape (recipe d m k) J (dense d m p)
      (Rebuild.empty m p) id (Code.get (.seq .fst (rawR d m p))))
      (Packet.shape (law:=law) (s:=Rebuild.empty m p)
        (f:=(id : Fin p → Fin p))) (factor 4096) (overhead m 64 16) :=
  online (machine d m hk (by decide)) (denseDesk d m p) (denseDisplay d m p)
    (inlet d m p) hd (Spots.blank _) law hu (by decide)

open Polynomial Internal
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {a : A K} {y : Storage A K} {N v0 h w₀ : ℕ} {pay : ℕ → ℕ}
    {C : Mid m K} {R : EntryTable m p K} {v u₀ : Probe p K}
    {a₀ : Fin m → K} {z : Fin d → K}
    {P Q : ℕ[X]}

theorem prepared (machine : Machine G c) (t₀ : Desk T c b)
    (q : Display T.depot c w) (data : Inlet f r c b)
    (hd : Describes D Y) (hx : x.Model s) (hu : Holds J u) (hc : 256 ≤ c)
    (hg : Rebuild.Valid G t P Q) (ht : Open T g a v0 w₀ h pay z a₀ C R v u₀)
    (hy : Y.Compatible C R v) (hv : Small g (Y.allowance v0) v)
    (hj : J.Valid C R v u₀)
    (he : Function.Injective f) (hp : Forest.Panel E R (Rebuild.map f))
    (hs : s.Valid R) (hi : Inside E Y.forest.active)
    (hr : Delivers g r a (R.submatrix id f) 4 h) (ha : Rep N A y a) :
    let out := (online machine t₀ q data hd hx (Law.of_valid hj) hu hc).run (height g) y
    let z := shapeW J (Fintype.card I) w₀ t pay
    ∃ (l : Packet (Law.of_valid hj) s f) (t : Storage (Expansion.Columns m p) K)
        (a' : Expansion.Columns m p K),
      out.val = some ⟨l,t⟩ ∧ Shaped g v0 C R l.shape a' ∧ Rep (N+z) _ t a' ∧
      Credit N (factor c) (overhead m b w) z out.work ∧
      out.peak ≤ shapeH P Q m (Fintype.card I) v0 h := by
  have ok := (online machine t₀ q data hd hx (Law.of_valid hj) hu hc).ok (height g) ha
  exact ok.arrives (Rebuild.shaped hg ht hy hv hj he hp hs hi hr)

end Exterior
end Rank2.UniformForest
