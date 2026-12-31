import Rank2.OnlinePrime.Loops

/-!
Keep the three source-level constructors out of the closure of each
short-circuiting scan. In particular no dictionary of Fin m values is
needed to express the source operation that emits a single address.
-/
set_option autoImplicit false
namespace Rank2.Online.EC
open Internal Merge.Formula
variable {I : Type} [Numbered I] {A B : Wire} {a b d c : ℕ}

abbrev Family (I : Type) (A B : Wire) :=
  (I → Code A Flag) × (I → Code A B) × Code A B

@[noinline,nospecialize] def search (s : Guard (Family I A B))
    (e : ∀ i, EC (s.spec.1 i) c a) (f : ∀ i, EC (s.spec.2.1 i) c b)
    (g : Unit → EC s.spec.2.2 c d) (hc : a+max b d+1 ≤ c) :
    EC (Frag.seekList s.spec.1 s.spec.2.1 s.spec.2.2 (indices I)) c d :=
  Numbered.loop (P:=fun l => EC (Frag.seekList s.spec.1 s.spec.2.1 s.spec.2.2 l) c d)
    (fun _ => by rw [Frag.seekList]; exact g ())
    (fun i _ ih => by
      rw [Frag.seekList]
      exact ((e i).cond (fun _ => f i) ih hc).up (Nat.zero_le _))

@[macro_inline] def scanGuarded [Fintype I]
    {p : I → Code A Flag} {q : I → Code A B} {r : Code A B}
    (e : ∀ i, EC (p i) c a) (f : ∀ i, EC (q i) c b) (g : Unit → EC r c d)
    (hc : a+max b d+1 ≤ c := by decide) : EC (Frag.seek p q r) c d :=
  Guard.call (P:=fun s : Family I A B =>
    (∀ i, EC (s.1 i) c a) → (∀ i, EC (s.2.1 i) c b) →
    (Unit → EC s.2.2 c d) → a+max b d+1 ≤ c →
    EC (Frag.seekList s.1 s.2.1 s.2.2 (indices I)) c d)
    search (p,q,r) e f g hc

end Rank2.Online.EC

