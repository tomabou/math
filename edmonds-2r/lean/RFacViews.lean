import RSheets
import UFacEntry

/-!
# Stored factors and a shared family of entry networks

One address lookup selects the factor pair of a variable. A second
lookup selects its coefficient. Every entry network uses the same
interaction table and reads one row and one column of the other two
tables. No table is copied when a network is selected.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

abbrev factorPair {J K : Type} [Ix J] [Ix K] : Image (Coeff.Pair J K) :=
  fun p => both (mat p.left) (mat p.right)

def factors {I J K : Type} [Ix I] [Ix J] [Ix K] : Image (UpdateSlots I J K) :=
  fun z => vec factorPair (fun i : I =>
    ⟨Matrix.of (fun j b => z.left j (i,b)), Matrix.of (fun b k => z.right (i,b) k)⟩)

def family {I J K : Type} [Ix I] [Ix J] [Ix K] : Image (J → K → Network I) :=
  fun r => both (fun d => ∀ j k, mat (r j k).coeff d)
    (both (fun d => ∀ j k a, wire ((r j k).out a) (d.atIdx (Ix.equiv (j,a)).val))
      (fun d => ∀ j k a, wire ((r j k).inp a) (d.atIdx (Ix.equiv (a,k)).val)))

variable {E : Type} {γ : Env E} {I J K : E → Type}
    [∀ w, Ix (I w)] [∀ w, Ix (J w)] [∀ w, Ix (K w)]
    {z : ∀ w, UpdateSlots (I w) (J w) (K w)}

def Reads.factorLeft (hz : Reads γ (fun w => factors (z w))) :
    M γ (fun w => (z w).left) := by
  intro D δ σ s j c hj hc
  have pair := hz.vec s _ (hc.fst Width.bool)
  exact (pair.left.mat Width.bool).get hj (hc.snd Width.bool)

def Reads.factorRight (hz : Reads γ (fun w => factors (z w))) (hk : Width γ K) :
    M γ (fun w => (z w).right) := by
  intro D δ σ s c k hc hk'
  have pair := hz.vec s _ (hc.fst Width.bool)
  exact (pair.right.mat (hk.sub s)).get (hc.snd Width.bool) hk'

def Reads.entry {r : ∀ w, J w → K w → Network (I w)} {j : ∀ w, J w} {k : ∀ w, K w}
    (hr : Reads γ (fun w => family (r w))) (hi : Width γ I) (hk : Width γ K)
    (a : Index γ j) (b : Index γ k) : N γ (fun w => r w (j w) (k w)) := by
  unfold family at hr
  have channels := hi.prod Width.bool
  constructor
  · exact (hr.left.weaken (fun w _ h => h (j w) (k w))).mat channels
  · intro D δ σ s c hc
    exact (hr.right.left.sub s).lookup ((a.sub s).prod hc (channels.sub s))
      (fun w _ h => h (j (σ w)) (k (σ w)) (c w))
  · intro D δ σ s c hc
    exact (hr.right.right.sub s).lookup (hc.prod (b.sub s) (hk.sub s))
      (fun w _ h => h (j (σ w)) (k (σ w)) (c w))

end SymbolicRank.Indexed
