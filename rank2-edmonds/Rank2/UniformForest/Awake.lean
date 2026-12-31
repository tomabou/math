import Rank2.UniformForest.Dense

/-! Correctness, costs and height of one online rebuild, with the same
executed path as the original certificate. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest Online
namespace Activation
open Rebuild
variable {A : Wire} {c d : ℕ}
    {M : Memory m p} {T : Task A d m p} {D : Sheet m}
    {E : Support m} {pins : Pointers E p} {a : Spots m p}
    {G : Kit d m} {r : Bank A (Line m) (Fin n)} {e : Fin n → Fin p}

open Polynomial Internal
variable {K I : Type} [Fintype I] [Field K] [DecidableEq K] {g : Gauge K}
    {x : A K} {y : Storage A K} {N v0 h : ℕ} {pay : ℕ → ℕ}
    {C : Mid m K} {R : EntryTable m p K} {v u₀ : Probe p K}
    {a₀ : Fin m → K} {z : Fin d → K}
    {P Q : ℕ[X]} {f : I → Fin p} {s : Bank A (Line m) I}

theorem woke (machine : Machine G c) (desk : Desk T c b) (data : Inlet f s c b)
    (hd : Describes D M) (ha : a.Model pins)
    (hg : Rebuild.Valid G t P Q) (ht : Open T g x v0 w h pay z a₀ C R v u₀)
    (hy : M.Compatible C R v) (hv : Small g (M.allowance v0) v)
    (he : Function.Injective f) (hp : Forest.Panel E R (Rebuild.map f))
    (hs : pins.Valid R) (hi : Inside E M.forest.active)
    (hr : Delivers g s x (R.submatrix id f) 4 h) (hx : Rep N A y x) :
    let out := (wakeRun machine desk data hd ha).run (height g) y
    let q := wakeW m p (Fintype.card I) w t

    ∃ (l : Stamp M pins (Rebuild.map f)) (s : Storage (Expansion.Columns m p) K)
        (a' : Expansion.Columns m p K),
      out.val = some ⟨l,s⟩ ∧
      Expansion.Updated M g v0 C R l.view a' ∧ Rep (N+q) _ s a' ∧
      Credit N c (98*m+3*b+680) q out.work ∧
      out.peak ≤ Expansion.peak P Q m (Fintype.card I) v0 h := by
  have ok := (wakeRun machine desk data hd ha).ok (height g) hx
  exact ok.arrives (Rebuild.woke hg ht hy hv he hp hs hi hr)

end Activation
end Rank2.UniformForest
