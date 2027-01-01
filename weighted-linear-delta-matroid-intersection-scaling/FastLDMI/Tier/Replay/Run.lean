import FastLDMI.Tier.Route.Ready
import FastLDMI.Tier.Sectional.Diagonal

/-! # Replay data, stage prices and old and new coordinate changes -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Replay
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional Route
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}

open Material
variable {G : Sq K (m+n)} {Z : Grid (Fin m) (Fin n) K} {w₀ u₀ : Fin n}
  {Z₀ : Square K m k} {B : Matrix V V K}

variable {z : Locus policy F}


structure Run (z : Locus policy F) (r : Axis V) (e : V ≃ Fin m)
    (B : Matrix V V K) (X : Square K m k) (D : Finset (Fin m))
    (v : Reform.Archive K k m) (R : Rect K k m) : Prop where
  candidate : Candidate z r e B X D
  pivot : Trial.Projection (rootmap z e B) D v.matrix
  answers : Trial.Answers e F X D R
  correct : Reform.Correct e F (z.stage 0).q D R v.matrix v

def plan (z : Locus policy F) (e : V ≃ Fin m) (D : Finset (Fin m))
    (v : Reform.Archive K k m) :=
  Reform.priceAt v e (z.stage 0).q D

def current (z : Locus policy F) (e : V ≃ Fin m)
    (v : Reform.Archive K k m) (t : ℕ) :=
  slide (diagonal (z.group e t) (Reform.contactAt v t)) * basis (Reform.basisAt v t)

def combine (A T : Polar.Change (Fin m) K) (D : Finset (Fin m)) :=
  T * turn K D * A⁻¹

def stageMap (z : Locus policy F) (e : V ≃ Fin m) (D : Finset (Fin m))
    (v : Reform.Archive K k m) (t : ℕ) (d : t ≤ k) :=
  combine (z.entry e t d) (current z e v t) D

def fanAt (v : Reform.Archive K k m) (α : Fin k) :=
  basis (Reform.localFan v α)

def feeAt (z : Locus policy F) (e : V ≃ Fin m) (v : Reform.Archive K k m) (α : Fin k) :=
  Sectional.enter (z.group e α) (z.group e (α.val+1)) (Reform.contactAt v α)

def pre (z : Locus policy F) (e : V ≃ Fin m) (v : Reform.Archive K k m) (α : Fin k) :=
  slide (diagonal (z.group e (α.val+1)) (Reform.contactAt v α)) * basis (Reform.basisAt v α)

def beforeFan (z : Locus policy F) (e : V ≃ Fin m) (D : Finset (Fin m))
    (v : Reform.Archive K k m) (α : Fin k) :=
  combine (z.entry e (α.val+1) α.isLt) (pre z e v α) D

def finish (z : Locus policy F) (e : V ≃ Fin m) (v : Reform.Archive K k m) :=
  remainder (z.group e k) (Reform.contactAt v k)

def fully (v : Reform.Archive K k m) :=
  slide (Reform.contactAt v k) * basis (Reform.basisAt v k)

def fullMap (z : Locus policy F) (e : V ≃ Fin m) (B : Matrix V V K)
    (D : Finset (Fin m)) (v : Reform.Archive K k m) :=
  combine (rootmap z e B) (fully v) D

theorem combine_spec (a : Iso A) (T : Polar.Change (Fin m) K) (D : Finset (Fin m)) :
    combine A T D * A = T * turn K D := by
  rw [combine,Matrix.mul_assoc,nonsing_inv_mul _ a.unit,Matrix.mul_one]

theorem combine_iso (a : Iso A) (b : Iso A₁) (D : Finset (Fin m)) :
    Iso (combine A A₁ D) := (b.mul (turn_iso ..)).mul a.inv

theorem combine_change (A T G H : Polar.Change (Fin m) K) (D : Finset (Fin m)) :
    combine (G * A) (H * T) D = H * combine A T D * G⁻¹ := by
  simp only [combine,Matrix.mul_inv_rev,Matrix.mul_assoc]

theorem pre_step (z : Locus policy F) (e : V ≃ Fin m) (v : Reform.Archive K k m) (α : Fin k) :
    pre z e v α = slide (feeAt z e v α) * current z e v α := by
  rw [pre,current,feeAt,Sectional.enter,←Matrix.mul_assoc,slide_mul,sub_add_cancel]

theorem partial_step (z : Locus policy F) (e : V ≃ Fin m) (D : Finset (Fin m))
    (v : Reform.Archive K k m) (α : Fin k) :
    beforeFan z e D v α =
      slide (feeAt z e v α) * stageMap z e D v α.val α.isLt.le * (motion e (F α))⁻¹ := by
  rw [beforeFan,Locus.entry,pre_step,combine_change]
  rfl

theorem finish_step (z : Locus policy F) (e : V ≃ Fin m) (v : Reform.Archive K k m) :
    fully v = slide (finish z e v) * current z e v k := by
  rw [fully,current,finish,remainder,←Matrix.mul_assoc,slide_mul,sub_add_cancel]

theorem full_step (z : Locus policy F) (e : V ≃ Fin m) (B : Matrix V V K)
    (D : Finset (Fin m)) (v : Reform.Archive K k m) :
    fullMap z e B D v =
      slide (finish z e v) * stageMap z e D v k le_rfl * (slide (Stream.root e B))⁻¹ := by
  rw [fullMap,rootmap,finish_step z e,combine_change]
  rfl


end
end FastLDMI.Tier.Replay
