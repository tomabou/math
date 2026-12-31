import Rank2.Internal.Subcall

/-! Dispatch on the observed cardinality. Only the matching shape's
subroutine executes. The bound accounts for a linear number of index
comparisons for each dispatch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Polynomial Bundle Prepared Frag
open Forest (Tree)

abbrev Pool (d m : ℕ) := (k : ℕ) → k ≤ m → Atom d k

variable {K : Type} [Field K] [DecidableEq K] {m d h k : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K} {T : Tree (Support.all m)}
    {g : Gauge K} {z : Fin d → K} {zero : Fin m}
    {A : Type} [Monoid A] {G : Web (Fin m) A} {p : Priority G}
    {σ f l u : Fin m → Fin m} {t : Prepared d m K} {P : ℕ[X]}
    {q : Pool d m} {w : ℕ → ℕ} {need : Bool} {L : Set (Fin m)}

def shape (d : ℕ) (i : Fin (m+1)) : Code (Indexed d m) Flag :=
  let k : Code (Indexed d m) Index := .seq .snd .fst
  both (.le k (.number i.val)) (.le (.number i.val) k)

def dispatch (q : Pool d m) : Code (Indexed d m) (Prediction m) :=
  seek (shape d) (fun i => subcall (q i.val (Nat.le_of_lt_succ i.isLt)) (Nat.le_of_lt_succ i.isLt)) (noWitness m)

def dispatchW (m k : ℕ) (w : ℕ → ℕ) := (m+1)*7 + subW m k (w k)

theorem shape_ok (g : Gauge K) (t : Source d m K) (k : ℕ) (u : Fin m → Fin m)
    (i : Fin (m+1)) :
    Tests g (shape d i) (t,k,u) (i.val = k) 6 0 := by
  have hp := Peek.snd (A := Source d m) (B := Packing.Output m) g t (k,u)
  have hk := hp.left.cost (h := 0) trivial
  have hi := Cost.number g (A := Indexed d m) (t,k,u) i.val
  exact ((hk.le hi).both (hi.le hk)).iff
    ⟨fun h => le_antisymm h.2 h.1,fun he => ⟨he.ge,he.le⟩⟩

theorem dispatch_ok (hq : ∀ k hk, AtomCorrect need (q k hk) (w k) P) (hd : 5 < d)
    (hp : Prepared.Valid g h z T a C b)
    (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hL : L.Nonempty) (hat : Atomic (system hl ha) L) (hli : Linked (system hl ha) L)
    (hu : Packed L u) (p : Priority G) (σ f l : Fin m → Fin m) :
    Yields g (dispatch q) (source (packet z T a C b) p σ f l,L.ncard,u)
      (fun y => Verdict need a C b (Vacant a C b L) y.1 y.2)
      (dispatchW m L.ncard w) (subH P m h d) := by
  let t := source (packet z T a C b) p σ f l
  have hs (i : Fin (m+1)) := (shape_ok g t L.ncard u i).weaken le_rfl
    (Nat.zero_le (subH P m h d))
  have hh (i : Fin (m+1)) (hi : i.val = L.ncard) :
      Yields g (subcall (q i.val (Nat.le_of_lt_succ i.isLt)) (Nat.le_of_lt_succ i.isLt)) (t,L.ncard,u)
        (fun y => Verdict need a C b (Vacant a C b L) y.1 y.2)
        (subW m L.ncard (w L.ncard)) (subH P m h d) := by
    have ht := subcall_ok (hq i.val (Nat.le_of_lt_succ i.isLt)) hd hp (show i.val ≤ m from Nat.le_of_lt_succ i.isLt)
      hl ha hL hat hli (hu.slots (Nat.le_of_lt_succ i.isLt) hi) p σ f l
    rw [← hi]
    exact ht
  have hc := Yields.seek (r := noWitness m) (q := fun i : Fin (m+1) => subcall (q i.val (Nat.le_of_lt_succ i.isLt)) (Nat.le_of_lt_succ i.isLt)) hs hh (fun hn => by
    exact False.elim (hn ⟨L.ncard,Nat.lt_succ_of_le (slots_le _)⟩ rfl))
  rw [Fintype.card_fin] at hc
  exact hc

end Rank2.Internal.Cut

