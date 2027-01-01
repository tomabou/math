import RRank
import RShort
import UComplete

/-! # Assembling the rank certificate in the working field -/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Edmonds

variable {E : Type} {γ : Env E}

def Makes.rankCert {I J K : E → Type}
    [∀ w, Ix (I w)] [∀ w, Ix (J w)] [∀ w, Ix (K w)]
    [∀ w, DecidableEq (I w)] [∀ w, DecidableEq (J w)] [∀ w, DecidableEq (K w)]
    {A : ∀ w, Matrix (J w) (K w) Slot}
    {B : ∀ w, I w → Matrix (J w) (K w) Slot}
    {solver : ∀ w, ScalarJob (I w)} {n : E → ℕ} {g : E → Fin 3 → Slot}
    (hi : Width γ I) (hj : Width γ J) (hk : Width γ K) (hn : Num γ n)
    (ha : M γ A) (hb : Sheets γ B) (hg : V γ g) (hl : ScalarCode γ solver) :
    Makes γ (fun w => Job.rankCert (n w) (A w) (B w) (g w) (solver w))
      (fun _ => certRep) := by
  unfold Job.rankCert
  refine (rankLoop hi hj hk hn ha hb hl).bind ?_
  intro D δ σ s a ans
  exact shorten (hi.sub s) (hj.sub s) (hk.sub s) (ha.sub s) (hb.sub s)
    ans.right.right.right (hg.sub s) ans.left

variable {m n p : E → ℕ}

def Num.grid (hm : Num γ m) : Num γ (fun w => gridSize (m w)) :=
  (Num.lit 32).mul ((hm.add (Num.lit 2)).pow 3)

def Num.size (hm : Num γ m) (hn : Num γ n) (hp : Num γ p) :
    Num γ (fun w => Edmonds.size (m w) (n w) (p w)) := (hm.add hn).add hp

def Makes.complete {A : ∀ w, Rect (n w) (p w) Slot}
    {B : ∀ w, Fin (m w) → Rect (n w) (p w) Slot}
    {G : ∀ w, Fin (gridSize (m w)) → Slot}
    (hm : Num γ m) (hn : Num γ n) (hp : Num γ p)
    (ha : M γ A) (hb : Sheets γ B) (hg : V γ G) :
    Makes γ (fun w => Job.complete (A w) (B w) (G w)) (fun _ => certRep) := by
  have hi : Width γ (fun w => Fin (m w)) := hm
  have h := hm.size hn hp
  have three : V γ (fun w => G w ∘ Fin.castLE (grid_three (m w))) := by
    intro D δ σ s i a
    exact hg s (fun w => Fin.castLE (grid_three (m (σ w))) (i w)) a
  exact rankCert hi hn hp h ha hb three (ScalarCode.scalar hi hm hm.grid hg
    (fun w => (le_max_left _ _).trans (grid_ok (m w))))

end SymbolicRank.Indexed
