import Rank2.Forest.RebuildDesk
import Rank2.Forest.RebuildOrder

/-! The active set, its permanent pointers and the renewed probe.
The terminal panel is copied once to an ordinally indexed array. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Rebuild
open Fast Run Polynomial Circuit Internal Code
open scoped Classical

variable {m p d w h c t : ℕ} {I K : Type} [Fintype I] [Field K] [DecidableEq K]
    {A : Wire} {g : Gauge K} {x : A K} {T : Task A d m p}
    {C : Mid m K} {R : EntryTable m p K} {v v₀ : Probe p K}
    {a : Fin m → K} {z : Fin d → K} {pay : ℕ → ℕ}
    {G : Kit d m} {P Q : ℕ[X]} {Y : Memory m p}
    {E : Support m} {s : Pointers E p} {e : I → Fin p} {r : Bank A (Line m) I}

def order (r : Bank A (Line m) I) : Bank A (Line m) (Fin (Fintype.card I)) :=
  fun i j => r i ((Fintype.equivFin I).symm j)

def wake (G : Kit d m) (Y : Memory m p) (T : Task A d m p) (s : Pointers E p)
    (e : I → Fin p) (r : Bank A (Line m) I) :
    Flow A (fun _ : Expansion m p => Expansion.Columns m p) :=
  .keep (.matrix (arrange e r)) (Expansion.run Y s (.seq .fst T.alphabet)
    (map e) .snd (.seq .fst T.probe) (Bank.pull .fst (Code.get T.live))
    (Bank.pull .fst T.core) (G.apart _) G.avoid)

def wakeW (m p n w t : ℕ) :=
  matCost (m*2) n 4 + Expansion.work m p n w (t*width n) t

theorem woke (hg : Valid G t P Q) (ht : Open T g x c w h pay z a C R v v₀)
    (hy : Y.Compatible C R v) (hv : Small g (Y.allowance c) v)
    (he : Function.Injective e) (hp : Panel E R (map e)) (hs : s.Valid R)
    (hi : Inside E Y.forest.active) (hr : Delivers g r x (R.submatrix id e) 4 h) :
    Arrives g (wake G Y T s e r) x (Expansion.Updated Y g c C R)
      (wakeW m p (Fintype.card I) w t) (Expansion.peak P Q m (Fintype.card I) c h) := by
  let n := Fintype.card I
  let M := R.submatrix id (map e)
  let B := Mat (Line m) (Fin n)
  have hr' : Delivers g (arrange e r) x M 4 h :=
    hr.rows id (schedule e)
  have hm := hr'.pack
  rw [Fintype.card_fin,show Fintype.card (Line m) = m*2 by simp [Line]] at hm
  have hh : Reads g (Code.snd (A := A) (B := B)) (x,M) M 0 h :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  have hu : Function.Injective (map e) := he.comp (schedule e).injective
  have ha := Expansion.executed hg.avoid (hg.apart n) ht.alphabet
    (before_meets (D := B) (ht.grid.weaken le_rfl (Nat.zero_le c)) M)
    hy hv hu hp hs hi hh hr'.small
    (before_meets (D := B) (ht.probe.weaken le_rfl (Nat.zero_le h)) M)
    (hv.mono ((cap _ _).trans ht.cap))
    ((ht.current.weaken ht.read le_rfl).before (B := B) M) (ht.core.before (B := B) M)
  exact (Arrives.keep hm ha).weaken le_rfl (by unfold Expansion.peak n; omega)

omit [DecidableEq K] in
theorem updated {L : Expansion m p} {y : Expansion.Columns m p K}
    (ht : Expansion.Updated Y g c C R L y) :
    Current g c R y.1 y := by
  refine ⟨Prod.ext rfl ht.current,ht.live.bound.mono (cap _ _)⟩

end Rank2.Forest.Rebuild
