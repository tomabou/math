import Rank2.OnlineBristle.Shelves

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Forest.Space UniformForest UniformForest.Queue Internal Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


open OnlineBundle
variable {p o t : ℕ} {Y : Memory m p}

structure Description where
  out : Wire
  work : ℕ

def Matrices (v : ℕ → Wire) := ∀ i : ℕ, ∃ I J : Type, v i = Mat I J

variable (g : Guard (ℕ → Wire)) (h : Matrices g.spec)

def leaf (i : ℕ) (e : ∃ I J : Type, g.spec i = Mat I J) : Wire :=
  Mat e.choose e.choose_spec.choose

def describe (g : Guard (ℕ → Wire)) (h : Matrices g.spec) :
    ℕ → ℕ → ℕ → Description
  | 0,_,o => ⟨leaf g o (h o),16⟩
  | t+1,s,o =>
    let a := describe g h t (s/2) o
    let b := describe g h t (s/2) (o+s/2)
    ⟨Both a.out b.out,a.work+b.work+24⟩

theorem described (t s o : ℕ) (hs : s = 2^t) :
    (describe g h t s o).out = tree g.spec t o ∧
    (describe g h t s o).work+24 ≤ 40*s := by
  induction t generalizing s o with
  | zero =>
    subst s
    exact ⟨(h o).choose_spec.choose_spec.symm,by change 16+24 ≤ 40*1;decide⟩
  | succ t ih =>
    rw [pow_succ] at hs
    have hl : s/2 = 2^t := by omega
    obtain ⟨ha,he⟩ := ih _ o hl
    obtain ⟨hb,hf⟩ := ih _ (o+s/2) hl
    rw [describe,tree]
    constructor
    · exact congrArg₂ Both ha (hb.trans (by rw [hl]))
    dsimp only
    omega

theorem all_matrices (Y : Memory m p) (r : Bristle.Index Y) (S : Finset Y.nodes) :
    Matrices (fun i => OnlineShelf.wire Y r (OnlineShelf.locate Y S i)) := by
  intro i
  change ∃ I J : Type, OnlineShelf.wire Y r (OnlineShelf.locate Y S i) = Mat I J
  cases OnlineShelf.locate Y S i with
  | none => exact ⟨_,_,rfl⟩
  | some j => exact ⟨_,_,rfl⟩

end Rank2.OnlineBristle

