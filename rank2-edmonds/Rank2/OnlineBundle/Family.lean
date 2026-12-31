import Rank2.Online.Descend
import Rank2.Online.Program
import Rank2.Forest.Flow

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBundle
open Online
open Forest Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {V : ℕ → Wire} {P : ∀ i, Code A (V i)}
    {o i h : ℕ} {x : A K} {y : ∀ i, (V i) K}

/-- A complete binary product. The leaves may all have different shapes.
The child containing an address is found by reading one bit. -/
def tree (V : ℕ → Wire) : ℕ → ℕ → Wire
  | 0, o => V o
  | h+1,o => Both (tree V h o) (tree V h (o+2^h))

def bundle (p : ∀ i, Code A (V i)) : (h o : ℕ) → Code A (tree V h o)
  | 0,o => p o
  | h+1,o => .pair (bundle p h o) (bundle p h (o+2^h))

def data (y : ∀ i, (V i) K) : (h o : ℕ) → (tree V h o) K
  | 0,o => y o
  | h+1,o => (data y h o,data y h (o+2^h))

def get (V : ℕ → Wire) (i : ℕ) :
    (h o : ℕ) → o ≤ i → i < o+2^h → Code (tree V h o) (V i)
  | 0,o,hl,hu =>
    have he : o = i := by rw [pow_zero] at hu;omega
    he ▸ (Code.arg (A:=V o))
  | h+1,o,hl,hu =>
    if he : i < o+2^h then .seq .fst (get V i h o hl he)
    else .seq .snd (get V i h (o+2^h) (by omega) (by rw [pow_succ] at hu;omega))

variable [Field K] [DecidableEq K] {g : K → ℕ} {cost : ℕ → ℕ}

theorem bundle_ok (hp : ∀ i, Meets ((P i).run g x) (y i) (cost i) H) (h o : ℕ) :
    Meets ((bundle P h o).run g x) (data y h o)
      (∑ i ∈ Finset.Ico o (o+2^h), cost i) H := by
  induction h generalizing o with
  | zero =>
    have he : Finset.Ico o (o+2^0) = {o} := by
      ext i; rw [Finset.mem_Ico,Finset.mem_singleton,pow_zero];omega
    rw [he,Finset.sum_singleton]
    exact hp o
  | succ h ih =>
    have ht := pair_meets (ih o) (ih (o+2^h))
    rw [Finset.sum_Ico_consecutive cost (Nat.le_add_right o (2^h)) (Nat.le_add_right (o+2^h) (2^h)),max_self] at ht
    rw [show o+2^(h+1) = o+2^h+2^h by rw [pow_succ];omega]
    exact ht

theorem get_ok (i h o : ℕ) (hl : o ≤ i) (hu : i < o+2^h) :
    Meets ((get V i h o hl hu).run g (data y h o)) (y i) 0 0 := by
  induction h generalizing o with
  | zero =>
    have he : o = i := by rw [pow_zero] at hu;omega
    subst o
    exact ⟨rfl,le_rfl,le_rfl⟩
  | succ h ih =>
    rw [get]
    split
    · next he =>
      exact seq_meets
        (show Meets ((Code.fst (A:=tree V h o) (B:=tree V h (o+2^h))).run g
          (data y h o,data y h (o+2^h))) (data y h o) 0 0 from ⟨rfl,le_rfl,le_rfl⟩)
        (ih o hl he)
    · next he =>
      exact seq_meets
        (show Meets ((Code.snd (A:=tree V h o) (B:=tree V h (o+2^h))).run g
          (data y h o,data y h (o+2^h))) (data y h (o+2^h)) 0 0 from ⟨rfl,le_rfl,le_rfl⟩)
        (ih _ (by omega) (by rw [pow_succ] at hu;omega))

end Rank2.OnlineBundle

