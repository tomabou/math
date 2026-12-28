import GMP.Queries.Ranks.Join

/-!
# Compiling the three types of comparison services

The input bound affects the number of slots and the duration
of a batch. The code for each service is fixed before those sizes
are chosen.
-/

namespace GMP.Queries.Ranks

open GMP.Cost GMP.Structures
open Levels Channels
open Anchor (Item Tuple tokens Within)
open Keys (Bit)

variable {R E V : Type} {d b c t L h : ℕ} {v : Kind}
open GMP.Panels.Dispatch (Request)
open GMP.Structures.Generation (WithState)
variable {a h' k : ℕ}
open Schedule (Picture ViewAt Relevant packet atOpen)
open Port (result)
variable {e g : ℕ} {u u' : V} {y : E} {s : Frame} {i j : ℕ}
  {x : Item R} {D : Schedule.Packet} {r : Request} {P : Item R → Prop}
  {p : Port R E v.d b} {q : Picture R V v} {value : Item R → Bit} {z z' : Env E}
  {f : R → Bit}

open Bounds

def lines (p : Port R E v.d b) (q : Picture R V v) (n m ℓ N : ℕ)
    (date : V → ℕ) :=
  rules p q (Bounds.t n m ℓ N) (length n m) (Schedule.width exponent (Time.width n)) date

def singleLog (p : Port R E v.d b) (q : Picture R V v) (n m ℓ N : ℕ)
    (date : V → ℕ) := (lines p q n m ℓ N date).log (header n m ℓ N).2 date

def pairLog (p : Port R E Kind.upper.d b) (q : Picture R V .upper)
    (live : Port R E Kind.lower.d g) (lo : Picture R V .lower)
    (n m ℓ N : ℕ) (date : V → ℕ) :=
  ((lines p q n m ℓ N date).join (lines live lo n m ℓ N date)).log (header n m ℓ N).2 date

theorem one (blank : R) (scalar : Scalar Bit R)
    (kind : v = .short ∨ v = .pair) (p : Port R E v.d b) :
    ∃ f : Posts.System R (Console E), ∀ {V : Type} (q : Picture R V v) (date : V → ℕ)
      {n m ℓ N : ℕ}, Bounds.Input n m ℓ N →
      Nonempty (Complete f (singleLog p q n m ℓ N date) n m ℓ N v) := by
  obtain ⟨f,pf⟩ := Schedule.build_one (routines v blank scalar p p) kind exponent arity
  refine ⟨f,?_⟩
  intro V q date n m ℓ N h
  have ne : v ≠ .upper := by rcases kind with rfl|rfl <;> decide
  have a : (lines p q n m ℓ N date).Supports (lines p q n m ℓ N date) := Rules.self
  exact pf (q := q) rfl h.fits (checked a rfl (answers a ne)) (stable a)

theorem two (blank : R) (scalar : Scalar Bit R)
    (p : Port R E Kind.upper.d b) (live : Port R E Kind.lower.d g) :
    ∃ f : Posts.System R (Console E), ∀ {V : Type} (q : Picture R V .upper)
      (lo : Picture R V .lower) (date : V → ℕ) {n m ℓ N : ℕ}, Bounds.Input n m ℓ N →
      Nonempty (Complete f (pairLog p q live lo n m ℓ N date) n m ℓ N .upper) := by
  obtain ⟨f,pf⟩ := Schedule.build_two (routines .upper blank scalar p live)
    (routines .lower blank scalar live live) exponent arity
  refine ⟨f,?_⟩
  intro V q lo date n m ℓ N h
  let hi := lines p q n m ℓ N date
  let bot := lines live lo n m ℓ N date
  have a : (hi.join bot).Supports hi := Rules.left
  have b : (hi.join bot).Supports bot := Rules.right
  exact pf (q := q) (y := lo) rfl h.fits (checked a rfl (answers b (by decide))) (checked
    b rfl (answers b (by decide))) (stable b)

end GMP.Queries.Ranks
