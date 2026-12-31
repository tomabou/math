import Rank2.Large.Repivot
import Rank2.Large.Bank

/-! Local panel update, followed by a broadcast of just its
new independent sparse columns. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Code Run Module

variable {m a b n w H D : ℕ} {I K : Type} [Field K] [DecidableEq K] [Fintype I] [Online.Address I]
  [DecidableEq I] {g : Gauge K} {p : Zones (Fin m)} {G : Finset (Fin m)}
  {V : Submodule K (Line m → K)} {P : Matrix (Line m) (Line m) K}
  {J : Finset (Line m)} {X : Matrix (Line G.card) I K}

namespace Scheme

abbrev Window (G : Finset (Fin m)) (I : Type) :=
  Both (Mat (Line m) (Line m)) (Mat (Line G.card) I)

def enrollAt (e : Scheme n w H D) (t : CompactIndex.Book G)
    (I : Type) [Fintype I] [Online.Address I] [DecidableEq I] :
    Flow (Window G I) (Window G I) (Finset I) :=
  (e.renew .fst .snd).withData
    (.pair (.seq .fst (getRows t.outer t.outer)) .snd)
    fun _ => .pair (.seq (.pair (.seq .fst .fst) .snd)
      (Rewrite.panel t.outer)) (.seq .fst .snd)

def enroll (e : Scheme n w H D) (G : Finset (Fin m)) (I : Type) [Fintype I] [Online.Address I] [DecidableEq I] :
    Flow (Window G I) (Window G I) (CompactIndex.Book G × Finset I) :=
  (CompactIndex.compute G).bind fun t => (e.enrollAt t I).map (t,·)

theorem enroll_ok (e : Scheme n w H D) (hp : Chart P J V) (hv : Divided p V)
    (hg : Closed p G) (hs : Small g b P) (hx : Small g b X)
    (hk : Fintype.card (Line G.card) ≤ n) (hi : Fintype.card I ≤ n) :
    ∃ P' F, Expanded P' F V ((axis K G)ᵀ * X) ∧
      Flow.Holds (e.enroll G I) (height g) (P,X) (P',X) (CompactIndex.canonical G,F)
        (12*w) (roof n H D b 7) := by
  have ht := CompactIndex.panel_ok G P g
  have hu : Small g b (localM G P) := by rw [localM_eq]; exact hs.submatrix _ _
  have h₀ : e.Done g b (localM G P,X)
      (Code.fst : Code (Both (Mat (Line G.card) (Line G.card)) (Mat (Line G.card) I)) _) (localM G P) 0 :=
    Done.start _ ⟨rfl,le_rfl,le_rfl⟩ hu
  have h₁ : e.Done g b (localM G P,X)
      (Code.snd : Code (Both (Mat (Line G.card) (Line G.card)) (Mat (Line G.card) I)) _) X 0 :=
    Done.start _ ⟨rfl,le_rfl,le_rfl⟩ hx
  obtain ⟨Q,F,hQ,_,hr⟩ := renew_ok h₀ h₁ hk hi (hp.portion hv hg)
  have hp₀ : Reads g (Code.fst : Code (Window G I) _) (P,X) P 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hx₀ : Reads g (Code.snd : Code (Window G I) _) (P,X) X 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hm : Meets ((Code.pair (.seq .fst .fst) .snd :
      Code (Both (Window G I) (Mat (Line G.card) (Line G.card)))
        (Rewrite.Input (Line m) (Line G.card))).run (height g) ((P,X),Q))
      (P,Q) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hx' : Reads g (Code.seq .fst .snd :
      Code (Both (Window G I) (Mat (Line G.card) (Line G.card))) _) ((P,X),Q) X 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hw := hr.withData (g := fun _ => .pair
      (.seq (.pair (.seq .fst .fst) .snd) (Rewrite.panel (label G))) (.seq .fst .snd))
    (pair_meets (seq_meets hp₀ ht) hx₀)
    (pair_meets (seq_meets hm (hp.patch_ok hv hg g Q)) hx')
  have hs' := CompactIndex.compute_ok G (height g) (W := Window G I) (P,X)
  have hu' := hs'.bind (f := fun t => (e.enrollAt t I).map (t,·))
    (hw.map (CompactIndex.canonical G,·))
  refine ⟨_,F,hp.stretch hv hg hQ,hu'.weaken ?_ (by omega)⟩
  have hh := CompactIndex.charges e (G := G) hk
  unfold CompactIndex.countLines at hh ⊢
  omega

end Scheme
end Rank2.Large
