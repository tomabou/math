import GMP.Locality.Endpoint
import GMP.Ownership.Stops

/-!
# A finite support before a continuation is reached

Even if no layout derivation is supplied for the continuation,
a successful prefix is insensitive to simultaneous changes outside
a small set of endpoint positions. In the proof we attach a fresh
well-typed continuation padded with more assignments than the
entire observed trace. It cannot be entered on any input returning
that trace. The actual program and its cost stay unchanged.
-/

namespace GMP.Execution.Locality.Prefix

open Ownership

abbrev Checked (p : GraphicCode) : Prop :=
  Typed p (.pair .index (.table .index)) (.table .bit)

abbrev Trace := Log (Array Bool)

private def delay : ℕ → GraphicCode
  | 0 => Stops.fallback
  | k+1 => .pipe (.value .arg) (delay k)

private theorem safe (k : ℕ) : Checked (delay k) := by
  induction k with
  | zero => exact Stops.typed_fallback
  | succ k ih => exact .pipe (.value .arg) ih

private theorem long (k : ℕ) (x : GMP.Input) : k ≤ ((delay k).eval x).2.length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact Nat.succ_le_succ ih

/-- All continuations produce the entire indicated trace. -/
def Finished (build : GraphicCode → GraphicCode) (x : GMP.Input) (z : Trace) : Prop :=
  ∀ p, (build p).eval x = z

/-- The interface permits arbitrary computation before and after
the call. A run either answers without consulting the continuation
or pays for an entire call on some input. -/
def Law (build : GraphicCode → GraphicCode) (domain : GMP.Input → Prop)
    (records : GMP.Input → Trace → Prop) : Prop :=
  (∀ p, Checked p → Checked (build p)) ∧
  (∀ x z, domain x → records x z → Finished build x z) ∧
  ∀ p x, domain x → records x ((build p).eval x) ∨
    ∃ u, (p.eval u).2.length ≤ ((build p).eval x).2.length

/-- The original observation and the entire physical execution are
unchanged for every continuation and every completion of the input
off a single set of at most one position per observed load. -/
def Stable (build : GraphicCode → GraphicCode) (domain : GMP.Input → Prop)
    (records : GMP.Input → Trace → Prop) (n : ℕ) (a : Array ℕ) (z : Trace) : Prop :=
  ∃ s : Finset ℕ, s.card ≤ z.2.count .load ∧ (∀ i ∈ s, i < a.size) ∧
    ∀ b : Array ℕ, domain (n,b) → a.size = b.size →
      (∀ i ∈ s, a[i]? = b[i]?) →
        records (n,b) z ∧ ∀ p, (build p).Executes (n,b) z

/-- The same finite set works for all simultaneous edits and
all continuations, including those with no layout certificate. -/
theorem locality {build : GraphicCode → GraphicCode} {domain : GMP.Input → Prop}
    {records : GMP.Input → Trace → Prop}
    (law : Law build domain records) {n : ℕ} {a : Array ℕ} {z : Trace}
    (stop : Finished build (n,a) z) :
    Stable build domain records n a z := by
  let k := z.2.length + 1
  let p := delay k
  have cert : Checked (build p) := law.1 _ (safe k)
  obtain ⟨s,small,size,same⟩ := endpoint cert n a
  rw [stop p] at small same
  refine ⟨s,small,size,?_⟩
  intro b inside len eq
  have record := same b len eq
  rcases law.2.2 p (n,b) inside with answer | ⟨u,cost⟩
  · rw [← record] at answer
    exact ⟨answer,fun q => ((build q).executes_iff _ _).mpr (law.2.1 _ _ inside answer q)⟩
  rw [← record] at cost
  exact False.elim ((Nat.not_succ_le_self _) ((long k u).trans cost))

theorem observed {build : GraphicCode → GraphicCode} {domain : GMP.Input → Prop}
    {records : GMP.Input → Trace → Prop}
    (law : Law build domain records) {n : ℕ} {a : Array ℕ} {z : Trace}
    (inside : domain (n,a)) (hit : records (n,a) z) :
    Stable build domain records n a z :=
  locality law (law.2.1 _ _ inside hit)

end GMP.Execution.Locality.Prefix
