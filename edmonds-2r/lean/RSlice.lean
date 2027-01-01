import RArrays

/-!
# Array slices for output probes

The row selected by an output probe is a pair consisting of the base
address and a reference to a flat matrix. An ordinary output vector
uses the same representation with base zero. Both are read one cell
at a time.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

abbrev slice {I : Type} [Ix I] : Image (I → Slot) :=
  fun v d => ∀ i, wire (v i) (d.snd.atIdx (d.fst.nat + (Ix.equiv i).val))

abbrev probeNet {I : Type} [Ix I] : Image (Network I) :=
  fun r => both (mat r.coeff) (both (slice r.out) (vec wire r.inp))

namespace Reads
variable {E : Type} {γ : Env E} {I J : E → Type}
    [∀ w, Ix (I w)] [∀ w, Ix (J w)] {r : ∀ w, Network (I w)}
    {v : ∀ w, I w → Slot} {A : ∀ w, Matrix (I w) (J w) Slot}

def asSlice (h : Reads γ (fun w => Indexed.vec wire (v w))) :
    Reads γ (fun w => slice (v w)) := by
  refine ((Num.lit 0).join h).weaken ?_
  rintro w d ⟨(e : d.fst = Word.num 0),hd⟩ i
  rw [e,Word.nat,zero_add]
  exact hd i

def asRow {i : ∀ w, I w} (h : Reads γ (fun w => Indexed.mat (A w)))
    (hi : Index γ i) (hj : Width γ J) :
    Reads γ (fun w => slice (A w (i w))) := by
  refine ((Num.mul hi hj).join h).weaken ?_
  rintro w d ⟨e,hd⟩ j
  rw [show d.fst = Word.num ((Ix.equiv (i w)).val * Ix.size (J w)) from e, Word.nat]
  rw [Nat.add_comm, Nat.mul_comm]
  exact hd (i w) j

def sliceView (h : Reads γ (fun w => slice (v w))) : V γ v := by
  obtain ⟨a,ha⟩ := h
  intro D δ σ s i hi
  obtain ⟨u,hu⟩ := s
  obtain ⟨k,hk⟩ := hi
  let z := a.compose u
  refine ⟨.apply .get (.apply .snd z .arg)
    (.apply .add (.apply .fst z .arg) k),fun w => ?_⟩
  have e : u.eval (δ w) = γ (σ w) := hu w
  have f : k.eval (δ w) = .num (Ix.equiv (i w)).val := hk w
  simp only [z,Term.eval_apply,Term.eval_compose,Term.eval_arg,e,f]
  exact ha _ (i w)

def asProbe (h : Reads γ (fun w => Indexed.net (r w))) :
    Reads γ (fun w => probeNet (r w)) :=
  h.left.join (h.right.left.asSlice.join h.right.right)

def probe (h : Reads γ (fun w => probeNet (r w))) (hi : Width γ I) : N γ r :=
  ⟨h.left.mat (hi.prod Width.bool), h.right.left.sliceView, h.right.right.vec⟩

end Reads
end SymbolicRank.Indexed
