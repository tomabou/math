import WLMI.Height.Start
import WLMI.Height.Guards

/-!
# Every reachable retained dictionary has a uniform bound

A lineage follows one retained matrix, starting at a widened factorization.
A lift takes a saved parent and an *arbitrary* child memo. Constraining the
memo to a genuine child output would only restrict the set of lineages.
The bounds are independent of depth and number of lifts.
-/
noncomputable section
namespace WLMI.Height
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin

variable {K : Type} [Field K] {g : Gauge K} {N r R u b l n : ℕ}

/-- Both representations supported by the solver. -/
inductive Dictionary (K : Type) (R : ℕ)
  | pack {n : ℕ} (A : Pack K n R)
  | dense {n : ℕ} (D : Family K n)

def Dictionary.ok (g : Gauge K) (l B : ℕ) : Dictionary K R → Prop
  | .pack A => PackOK g l B A
  | .dense D => DenseOK g l B D

variable [DecidableEq K]

/-- All paths through the matrix update formulas which pass the guards.
The alphabet and the initial matrices are fixed but every draw and every
price vector can be chosen adversarially. -/
inductive Lineage (U V : Mat K r N) (R : ℕ) (s : Alphabet K u) : Dictionary K R → Prop
  | start (v : Vec (Word u) N) (hr : r ≤ R)
      (hd : (Skin.total U V (letter s ∘ v)).det ≠ 0) :
      Lineage U V R s (.pack (Skin.Final.widen R (Skin.initial U V (letter s ∘ v))))
  | permute {n : ℕ} {A : Pack K n R} (h : Lineage U V R s (.pack A)) (e : Fin n ≃ Fin n) :
      Lineage U V R s (.pack (Skin.restrict A e))
  | down {n m : ℕ} {A : Pack K (n+m) R} (h : Lineage U V R s (.pack A))
      (v : Vec (Word u) (n+m)) (hd : (gross (view A) (letter s ∘ v)).det ≠ 0) :
      Lineage U V R s (.pack (Skin.first A (letter s ∘ v) : Pack K n R))
  | up {n m t : ℕ} {A : Pack K (n+m) R} (h : Lineage U V R s (.pack A))
      {L : Lens K (n+m) R t} {i : Fin (n+m)} {d : Memo n} (hs : Selects L)
      (v : Vec (Word u) m) (hd : WideGate L i A d (letter s ∘ v))
      (w : Wt (n+m)) (a : Colors (n+m)) (C E : ℝ) (y : Vec (Word u) (n+m))
      (hn : (gross (Skin.rise L i A d w a C E (letter s ∘ v)).1.showA (letter s ∘ y)).det ≠ 0) :
      Lineage U V R s (.pack
        (Skin.narrow (Skin.rise L i A d w a C E (letter s ∘ v)) (letter s ∘ y)).1)
  | switch {n : ℕ} {A : Pack K n R} (h : Lineage U V R s (.pack A)) :
      Lineage U V R s (.dense (view A))
  | relabel {n : ℕ} {D : Family K n} (h : Lineage U V R s (.dense D)) (e : Fin n ≃ Fin n) :
      Lineage U V R s (.dense (label e D))
  | project {n m : ℕ} {D : Family K (n+m)} (h : Lineage U V R s (.dense D))
      (v : Vec (Word u) (n+m)) (hd : (gross D (letter s ∘ v)).det ≠ 0) :
      Lineage U V R s (.dense (Flag.quotient D (letter s ∘ v) : Family K n))
  | lift {n m : ℕ} {D : Family K (n+m)} (h : Lineage U V R s (.dense D))
      {d : Memo n} (v : Vec (Word u) m) (hd : DenseGate D d (letter s ∘ v))
      (w : Wt (n+m)) (a : Colors (n+m)) (C E : ℝ) :
      Lineage U V R s (.dense (Flag.pivotNote D d w a C E (letter s ∘ v)).1)

variable {U V : Mat K r N} {s : Alphabet K u}

theorem Lineage.bound {D : Dictionary K R} (h : Lineage U V R s D)
    (hu : Table g U b) (hv : Table g V b) (hs : Letters g (letter s) l) :
    D.ok g l (inputBudget b l N r R g.loss) := by
  induction h with
  | start v hr hd => exact PackOK.initial hu hv (hs.comp v) hd hr
  | permute _ e ih => exact PackOK.permute ih e
  | down _ v hd ih => exact PackOK.down ih (hs.comp v) hd
  | up _ hl _ hd w a C E y hn ih => exact PackOK.up ih hl hd w a C E (hs.comp y) hn
  | switch _ ih => exact PackOK.dense ih
  | relabel _ e ih => exact DenseOK.permute ih e
  | project _ v hd ih => exact DenseOK.down ih (hs.comp v) hd
  | lift _ v hd w a C E ih => exact DenseOK.up ih (hs.comp v) hd w a C E

theorem Lineage.panels {A : Pack K n R} (h : Lineage U V R s (.pack A))
    (hu : Table g U b) (hv : Table g V b) (hs : Letters g (letter s) l) :
    let B := inputBudget b l N r R g.loss
    Table g (side (view A) A.1) B ∧ Table g A.2.1 B :=
  PackOK.entries (h.bound hu hv hs)

theorem Lineage.table {D : Family K n} (h : Lineage U V R s (.dense D))
    (hu : Table g U b) (hv : Table g V b) (hs : Letters g (letter s) l) :
    Table g D (inputBudget b l N r R g.loss) :=
  DenseOK.table (h.bound hu hv hs)

end WLMI.Height
end
