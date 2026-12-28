import GMP.Near.Bins.P7

/-!
# Ordinary lists for graphical matroid parity

All four checked programs use the same memory representation.
Their laws share the constants in both potential functions.
`Sizes.constant_work` and `Sizes.linear_work` bound rebuilding
over all numerical states. `charge` prices a query by a constant
plus the height of its union graph on success alone.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit

variable {E : Type}

structure Rates where
  inner : ℕ
  outer : ℕ
  cache : ℕ
  start : ℕ
  state : ℕ

def Priced (a : Access E) (A B K : ℕ) :=
  ∀ (N : Network) (x : Epoch) (R : Rule x) (S : Snapshot E) v c,
    Honors x S a → Labels (file x.1) N.g → Online N R S A B v → Permitted N R S c →
    let z := query a (v,c)
    Online N R S A B z.1.1 ∧ payload z.1.1 = payload v ∧
      Union.Result (Wanted N R S c) z.1.2 ∧
      z.2+balance S A B K z.1.1 ≤ balance S A B K v + charge N K z.1.2

structure Bounds (a : Access E) (g : Gate E) (r : Rates) : Prop where
  initial : ∀ y (S : Snapshot E) c e, Suitable y → S.valid e →
    let z := bootstrap (y,e)
    z.1.1 = y.1.1 ∧ z.1.2.1.2 = e ∧ Booted y S c z.1.2 ∧
      z.2+memoryBank S r.inner z.1.2 ≤ S.bank e+r.start*overhead y
  rebuild : ∀ (N : Network) s S c (m : Memory E) (R : Rule (home m,c)) P,
    Primed s S c m → Correct (home m,c) → Testing R S g P → Labels s N.g →
    let z := activate g ((N.g,R.copies),c,m)
    Online N R S r.inner r.outer z.1 ∧ payload z.1 = m.1.2 ∧
      z.2+balance S r.inner r.outer r.cache z.1 ≤
        memoryBank S r.inner m+r.state*effort (home m,c) R.copies P
  price : Priced a r.inner r.outer r.cache
  discard : ∀ (N : Network) (x : Epoch) (R : Rule x) (S : Snapshot E) v,
    Online N R S r.inner r.outer v →
    let z := release v
    z.1.1 = N.g ∧ z.1.2.1.2 = payload v ∧ Primed (file x.1) S x.2 z.1.2 ∧
      z.2+memoryBank S r.inner z.1.2 ≤ balance S r.inner r.outer r.cache v

theorem ordinary_bound (a : Access E) (g : Gate E) : ∃ r, Bounds a g r := by
  obtain ⟨A,B,K,q⟩ := query_spec a
  obtain ⟨D,s⟩ := activate_spec g A B K
  obtain ⟨F,i⟩ := bootstrap_spec (E := E) A
  exact ⟨⟨A,B,K,F,D⟩,i,s,q,fun _ _ _ _ _ h => release_spec h K⟩

end GMP.Near.Bins
