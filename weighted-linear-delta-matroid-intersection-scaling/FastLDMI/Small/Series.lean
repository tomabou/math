import FastLDMI.Small.Normal

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}

variable {g : Grove.Code.Result V K} {o : Leap.Report V K}

def motion (g : Grove.Code.Result V K) := g.climb.back * g.descend.back * g.remove.back
def applyOne (C : Finset V) (g : Grove.Code.Result V K) (A : Matrix V V K) :=
  cut C (A * motion g)
def series (C : Finset V) (A : Matrix V V K) (t : List (Leap.Entry V K)) :=
  t.foldl (fun B w => applyOne C w.result B) A

theorem jump_motion (z : Scene P C x L) (t : Beam C x.q p f)
    (v : Leap.High C x p f h) (s : 0 < u) :
    motion (Leap.Code.outcome C x h f u) = L * (Leap.basis C x h f u L)⁻¹ := by
  classical
  have b := Leap.High.scene z t v s
  have a := Prune.coherent b.forest univ
  dsimp only [motion,Leap.Code.outcome,Leap.basis]
  rw [Leap.Code.neutral_back,Matrix.mul_one,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    a.inv,(Leap.High.coherent z h f).inv,← Matrix.mul_assoc,← Matrix.mul_assoc,
    mul_nonsing_inv _ z.forest.whole.2.1,Matrix.one_mul]

theorem tick_motion (z : Scene P C x L) (a : Grove.Code.Done P C x L p f g) :
    motion g = L * (Grove.basis C P.mate x g.climb 1 L)⁻¹ := by
  have v := a.found
  have w := (z.change v).consistent
  have r := (Grove.Unit.interim z v).undo_ok
  have k := Prune.coherent (Grove.Unit.after z v).forest univ
  conv => lhs; rw [a.eqn]
  dsimp only [motion,Grove.Code.outcome,Grove.basis,Grove.post]
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.mul_inv_rev,w.inv,r.inv,k.inv,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    mul_nonsing_inv _ z.forest.whole.2.1,Matrix.one_mul]

theorem applyOne_eq (s : Span (inside C) e)
    (z : Borderless (inside C) L) (k : Borderless (inside C) M)
    (u : IsUnit M.det) (a : motion g = L * M⁻¹) (A : Matrix V V K) :
    (applyOne C g A).submatrix e e = A.submatrix e e * bridge M L e := by
  rw [applyOne,cut_sub s,a,(z.mul k.inv).right s,z.left s,bridge,k.sub_inv s u]

theorem series_eq (w : Leap.Trace P C h x L p f u o M)
    (s : Span (inside C) e) (A : Matrix V V K) :
    (series C A o.log).submatrix e e = A.submatrix e e * bridge M L e := by
  induction w generalizing A with
  | nil z _ =>
    rw [bridge,mul_nonsing_inv _ (z.trim.unit s),Matrix.mul_one]; rfl
  | endRun z t v p =>
    have b := (v.pass z t p).scene
    exact applyOne_eq s z.border b.border b.forest.whole.2.1 (jump_motion z t v p) A
  | @tick x L p f u g o M z t a _ _ ih =>
    have b := a.pass.scene
    change (series C (applyOne C g A) o.log).submatrix e e = _
    rw [ih,applyOne_eq s z.border b.border b.forest.whole.2.1 (tick_motion z a),
      Matrix.mul_assoc,bridge_comp (b.trim.unit s)]


end
end FastLDMI.Small
