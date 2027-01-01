import RElim
import RSheets
import RLoop
import UShortTrial

/-!
# Three trials for one coordinate

An elementary address comparison selects the replacement at the
chosen coordinate. The resulting view is read by the evaluation
routine without making a copy. The only scan here has length three.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

/-- Interface to the matrix evaluation routine for every choice of index domains. -/
def ShortEval : Type 1 :=
  ∀ {E : Type} {γ : Env E} {I J K : E → Type}
      [∀ w, Ix (I w)] [∀ w, Ix (J w)] [∀ w, Ix (K w)]
      {A : ∀ w, Matrix (J w) (K w) Slot} {B : ∀ w, I w → Matrix (J w) (K w) Slot}
      {x : ∀ w, I w → Slot},
    Width γ I → Width γ J → Width γ K → M γ A → Sheets γ B → V γ x →
      Makes γ (fun w => Job.eval (A w) (B w) (x w)) (fun _ => mat)

variable {E : Type} {γ : Env E} {I J K : E → Type}
    [∀ w, Ix (I w)] [∀ w, Ix (J w)] [∀ w, Ix (K w)]

def VRead.atUpdate [∀ w, DecidableEq (I w)] {X : E → Type}
    {R : ∀ w, Image (X w)} {x : ∀ w, I w → X w} {i : ∀ w, I w} {y : ∀ w, X w}
    (hx : VRead γ R x) (hi : Index γ i) (hy : Reads γ (fun w => R w (y w))) :
    VRead γ R (fun w => Function.update (x w) (i w) (y w)) := by
  intro D δ σ s j hj
  simpa only [Function.update_apply,decide_eq_true_eq] using
    Bit.ite (R := fun w => R (σ w)) (Index.eq hj (hi.sub s)) (hy.sub s) (hx s j hj)

namespace Makes
variable (evalJob : ShortEval) [∀ w, DecidableEq (J w)] [∀ w, DecidableEq (K w)]
    {A : ∀ w, Matrix (J w) (K w) Slot} {B : ∀ w, I w → Matrix (J w) (K w) Slot}
    {x : ∀ w, I w → Slot} {g : E → Fin 3 → Slot} {rank : E → ℕ} {i : ∀ w, I w}
include evalJob

def shortTest (hi : Width γ I) (hj : Width γ J) (hk : Width γ K)
    (ha : M γ A) (hb : Sheets γ B) (hx : V γ x) :
    Makes γ (fun w => Job.shortTest (A w) (B w) (x w)) (fun _ => elimResult) := by
  unfold Job.shortTest
  refine (evalJob hi hj hk ha hb hx).bind ?_
  exact fun s _ hm => elim (hj.sub s) (hk.sub s) hm

variable [∀ w, DecidableEq (I w)]

def shortTrial {k : E → Fin 3} (hi : Width γ I) (hj : Width γ J) (hk : Width γ K)
    (ha : M γ A) (hb : Sheets γ B) (hx : V γ x) (hg : V γ g)
    (hr : Num γ rank) (h : Index γ i) (hl : Index γ k) :
    Makes γ (fun w => Job.shortTrial (A w) (B w) (x w) (g w) (rank w) (i w) (k w))
      (fun _ => opt idx) := by
  unfold Job.shortTrial
  have view := hx.atUpdate (y := fun w => g w (k w)) h (hg.get hl)
  refine (shortTest evalJob hi hj hk ha hb view).bind ?_
  intro D δ σ s a hres
  refine (visit δ).bind ?_
  intro Z ζ ρ t _ _
  have rank' : Num δ (fun w => (a w).r) := hres.left
  have ok := Num.eq (rank'.sub t) (hr.sub (s.trans t))
  refine Makes.pure ?_
  simpa only [decide_eq_true_eq] using
    ok.ite (R := fun _ => opt (@idx (Fin 3) _)) (Reads.some (hl.sub (s.trans t))) Reads.none

def coordinate (hi : Width γ I) (hj : Width γ J) (hk : Width γ K)
    (ha : M γ A) (hb : Sheets γ B) (hx : V γ x) (hg : V γ g)
    (hr : Num γ rank) (h : Index γ i) :
    Makes γ (fun w => Job.coordinate (A w) (B w) (x w) (g w) (rank w) (i w))
      (fun _ => idx) := by
  unfold Job.coordinate
  refine (scan (I := fun _ => Fin 3) (X := fun _ => Fin 3) (R := fun _ => idx)
    (f := fun w => Job.shortTrial (A w) (B w) (x w) (g w) (rank w) (i w))
    (Num.lit 3) ?_).bind ?_
  · intro D δ σ s k hl
    exact shortTrial evalJob (hi.sub s) (hj.sub s) (hk.sub s) (ha.sub s) (hb.sub s)
      (hx.sub s) (hg.sub s) (hr.sub s) (h.sub s) hl
  · intro D δ σ s v hv
    exact Makes.pure (hv.getD (x := fun _ => 0) (Num.lit 0))

end Makes
end SymbolicRank.Indexed
