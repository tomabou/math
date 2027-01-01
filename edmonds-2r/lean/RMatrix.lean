import RLoop
import UMatrix

/-! # A first-order controller for dense arithmetic -/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

private structure Acc (n k : ℕ) where
  i : ℕ
  v : Slot
  valid : i+k ≤ n

namespace Makes
variable {E : Type} {γ : Env E} {I J K L : E → Type}
    [∀ w, Ix (I w)] [∀ w, Ix (J w)] [∀ w, Ix (K w)] [∀ w, Ix (L w)]
    {x y : ∀ w, I w → Slot}

def sum (hi : Width γ I) (hx : V γ x) :
    Makes γ (fun w => Job.sum (x w)) (fun _ => wire) := by
  refine Makes.loop (Y := fun w k => Acc (Ix.size (I w)) k)
    (fun w k a => Job.sumForwardAux (x w) k a.i a.valid a.v)
    (fun _ _ a => both (number a.i) (wire a.v)) hi
    (fun _ => ⟨0,0,by omega⟩) ((Num.lit 0).join Wire.zero) ?_ ?_
  · intro D δ σ s a ha
    simp only [Job.sumForwardAux]
    exact Makes.pure ha.right
  · intro D δ σ s k _ a ha
    simp only [Job.sumForwardAux]
    refine Begin.start ?_
    have hn : Num δ (fun i => (a i).i) := ha.left
    let j : ∀ i, Fin (Ix.size (I (σ i))) :=
      fun i => ⟨(a i).i,by have := (a i).valid; omega⟩
    refine Part.bind (add ha.right (hx s _ (Index.ofAddress _ j hn))) ?_
    intro Z ζ ρ t v hv
    refine Part.resume (fun i => ⟨(a (ρ i)).i+1,v i,by have := (a (ρ i)).valid; omega⟩)
      ((hn.sub t).succ.join hv) ?_
    exact fun _ => rfl

def dot (hi : Width γ I) (hx : V γ x) (hy : V γ y) :
    Makes γ (fun w => Job.dot (x w) (y w)) (fun _ => wire) := by
  unfold Job.dot
  refine (tab (R := fun _ => wire) (f := fun w i => Job.mul (x w i) (y w i))
    hi (fun s i a => mul (hx s i a) (hy s i a))).bind ?_
  intro D δ σ s v hv
  exact sum (hi.sub s) hv.vec

def vadd (hi : Width γ I) (hx : V γ x) (hy : V γ y) :
    Makes γ (fun w => Job.vadd (x w) (y w)) (fun _ => vec wire) := by
  unfold Job.vadd
  exact tab hi (fun s i a => add (hx s i a) (hy s i a))

def vscale {c : E → Slot} (hi : Width γ I) (hc : Wire γ c) (hx : V γ x) :
    Makes γ (fun w => Job.vscale (c w) (x w)) (fun _ => vec wire) := by
  unfold Job.vscale
  exact tab hi (fun s i a => mul (hc.sub s) (hx s i a))

def mm {A : ∀ w, Matrix (J w) (K w) Slot} {B : ∀ w, Matrix (K w) (L w) Slot}
    (hj : Width γ J) (hk : Width γ K) (hl : Width γ L) (a : M γ A) (b : M γ B) :
    Makes γ (fun w => Job.mm (A w) (B w)) (fun _ => mat) := by
  unfold Job.mm
  refine matrix hj hl ?_
  intro D δ σ s i j hi hj'
  exact dot (hk.sub s) ((a.sub s).row hi) ((b.sub s).col hj')

def mv {A : ∀ w, Matrix (J w) (K w) Slot} {v : ∀ w, K w → Slot}
    (hj : Width γ J) (hk : Width γ K) (a : M γ A) (b : V γ v) :
    Makes γ (fun w => Job.mv (A w) (v w)) (fun _ => vec wire) := by
  unfold Job.mv
  refine tab hj ?_
  intro D δ σ s i hi
  exact dot (hk.sub s) ((a.sub s).row hi) (b.sub s)

def vm {v : ∀ w, J w → Slot} {B : ∀ w, Matrix (J w) (K w) Slot}
    (hj : Width γ J) (hk : Width γ K) (a : V γ v) (b : M γ B) :
    Makes γ (fun w => Job.vm (v w) (B w)) (fun _ => vec wire) := by
  unfold Job.vm
  refine tab hk ?_
  intro D δ σ s j hj'
  exact dot (hj.sub s) (a.sub s) ((b.sub s).col hj')

end Makes
end SymbolicRank.Indexed
