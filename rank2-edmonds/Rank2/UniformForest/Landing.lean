import Rank2.UniformForest.Full

/-! Concrete boundary reconstruction, also usable at the start of
the first interval. -/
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
open Activation
def berthExtra (m : ℕ) := 1+32+1+charged m 64 16+1

@[macro_inline] def rawBerth (d : ℕ) (hk : 2 ≤ k) (hd : Describes D Y) (law : Law J) (hu : Holds J u) :
    FF' (Rebuild.boundary (recipe d m k) J) BerthData.view 4128 (berthExtra m) :=
  FF'.keep ((Activation.prepare d m p).mono (show 4096 ≤ 4128 by decide) le_rfl)
    (whole (machine d m hk (by decide)) (denseDesk d m p) (denseDisplay d m p)
      (inlet d m p) hd law hu (by decide))

structure Arrival (m p : ℕ) where
  Y : Memory m p
  J : Journal Y

def Draw (d k : ℕ) (D : Sheet m) (u : Mail m p) (v : Arrival m p) :=
  Describes D v.Y → Law v.J → Holds v.J u →
  FF' (Rebuild.boundary (recipe d m k) v.J) BerthData.view 4128 (berthExtra m)

@[noinline] def arrive {K : Type} [Field K] [DecidableEq K]
    (d : ℕ) (hk : 2 ≤ k) (v : Guard (Arrival m p))
    (hd : Describes D v.spec.Y) (law : Law v.spec.J) (hu : Holds v.spec.J u)
    (h : K → ℕ) (y : Storage (Rebuild.Input d m p) K) :=
  (rawBerth d hk hd law hu).run h y

@[noinline] def drawLanding (d : ℕ) (hk : 2 ≤ k) (D : Sheet m) (u : Mail m p)
    (v : Guard (Arrival m p)) : Draw d k D u v.spec :=
  fun hd law hu => { run := arrive d hk v hd law hu
                     ok := (rawBerth d hk hd law hu).ok
                     same := (rawBerth d hk hd law hu).same }

@[macro_inline] def berth (d : ℕ) (hk : 2 ≤ k) (hd : Describes D Y) (law : Law J) (hu : Holds J u) :
    FF' (Rebuild.boundary (recipe d m k) J) BerthData.view 4128 (berthExtra m) :=
  Guard.call (P:=Draw d k D u) (drawLanding d hk D u) ⟨Y,J⟩ hd law hu

theorem berthExtra_le (m : ℕ) : berthExtra m ≤ 4096*(m+1) := by
  unfold berthExtra charged Screening.fee overhead
  omega

theorem firstLaw (Y : Memory m p) : Law (Journal.empty Y) :=
  Law.of_valid (Journal.empty_valid Y (0 : Internal.Mid m ℚ) 0 0 0)

def initial (s : Notes m p) : Run (Mail m p) :=
  pass (clear m none) fun vs =>
  pass (clear m none) fun es =>
    .step ⟨s,vs,es⟩ 4

theorem initial_ok {n : Notes m p} (hs : Coded Y.stamp n) :
    Post (initial n) (12*m+24) 0 (Holds (Journal.empty Y)) := by
  refine ⟨⟨hs,?_,?_,?_,?_⟩,?_,le_rfl⟩
  · intro i
    exact (Finset.notMem_empty i.val i.property).elim
  · intro i _
    exact get_clear _ _
  · intro i
    exact (Finset.notMem_empty i.val i.property).elim
  · intro v _
    exact get_clear _ _
  · simp only [initial,clear,pass,Run.step]
    omega

@[macro_inline] def launch (d : ℕ) (hk : 2 ≤ k) (hd : Describes D Y)
    {s : Notes m p} (he : Coded Y.stamp s) :
    FF' (Rebuild.boundary (recipe d m k) (Journal.empty Y)) BerthData.view
      4128 (berthExtra m + (12*m+24)+1) :=
  let h := initial_ok he
  FF'.charge (initial s) ⟨h.work,Nat.eq_zero_of_le_zero h.peak⟩
    (berth d hk hd (firstLaw Y) h.val)

end Exterior
end Rank2.UniformForest

