import GMP.Queries.Epoch.Program

/-!
# Adding one anchored comparison graph to a stack
-/

namespace GMP.Queries.Epoch

open GMP.Cost Stack Keys.Index Net
open Anchor (Item Guide Tuple)
open Keys (Bit)

structure Stage (R Z Y : Type) (q : Quote) where
  code : Code R Z Y q.a q.d
  encode : Z → Run (Z × Y)
  test : ℕ → Item R × Tuple (q.d+1) → Y → Bit
  verified : Verified code q.rate
  reports : Net.reports q.a code.test test
  keys : Checked Bit encode
  scalar : Scalar Bit Y
  charges : GMP.Structures.Poly q.pay

variable {R Z Y W : Type} {q : Quote} {l : Layout}
  {f : Program (Item R) Z} {L : Protocol W (Item R) Z}
  {B T U : ℕ}

def zipKeys {I : Type} (a : Z → Run (Z × Y)) (b : Z → Run (Z × I)) :
    Z → Run (Z × Y × I) :=
  fun z =>
  Cost.bind (a z) fun u =>
  let r := frame b (u.2,u.1)
  ((r.1.2.1,r.1.1,r.1.2.2),r.2)

theorem zip_checked {I : Type} {a : Z → Run (Z × Y)} {b : Z → Run (Z × I)}
    (c : Checked Bit a) (d : Checked Bit b) : Checked Bit (zipKeys a b) := by
  certify_cost

def Stage.extend (v : Stage R Z Y q) (f : Program (Item R) Z) : Program (Item R) Z :=
  ⟨Layer q.a q.d R f.state,Y × f.key,Stack.attach v.code f.device,zipKeys v.encode f.encode,
    fun h => q.ceiling h (f.price h),v.verified.attach f.checks,zip_checked v.keys f.code,
    .pair v.scalar f.scalar,(Moderate.ceiling ⟨v.verified.works.poly,v.charges⟩ f.poly)⟩

def Stage.place (v : Stage R Z Y q) (l : Layout)
    (s : Supports f L (l.E.capacity q.a) l.E.h B l.A T U)
    (g : W → Guide R q.d) (u : W) :
    Status (Item R) (v.extend f).state :=
  Stack.status v.code l.E (g u)
    ((q.design l (f.price l.E.h)).terms s.ledger (L.date u)) (q.rate l.E.h) (s.status u)

/-- Opening, lookup and step conditions at a single depth.
    They depend neither on the child data type nor on its rate. -/
structure Ready (v : Stage R Z Y q) (L : Protocol W (Item R) Z) (l : Layout)
    (g : W → Guide R q.d) : Prop where
  pos : 0 < l.E.F
  cover : l.E.N ≤ l.E.F^q.a
  header : ∀ {u z P}, L.active u z P → Sized v.code.header z l.E (q.pay l.E.h)
  init : ∀ {u z P}, L.active u z P → l.W ∣ L.date u →
    Provides v.code.supply v.code.blank z l.E P (g u) (q.design l 0).supply
  scans : ∀ u, Anchor.Bounded (g u).fuel (g u).C (g u).H l.A q.k
  query : ∀ {u z P r}, L.query u z P r →
    (v.encode z).1.1 = z ∧ (v.encode z).2 ≤ q.pay l.E.h ∧
    (g u).answers P r (fun e => v.test l.E.h e (v.encode z).1.2) ∧
    Evaluates v.code.read z P r (q.pay l.E.h)
  edge : ∀ {u u' z z' P}, L.next u u' z z' P →
    (v.code.boundary z).1 = (z,decide (l.W ∣ L.date u+1)) ∧
    (v.code.boundary z).2 ≤ q.pay l.E.h ∧
    (v.code.shift z).1 = z' ∧ (v.code.shift z).2 ≤ q.pay l.E.h
  pass : ∀ {u u' z z' P}, L.next u u' z z' P → ¬ l.W ∣ L.date u+1 →
    Issued v.code.cuts z (g u) (g u') ((l.now+1)*q.pay l.E.h) l.now

end GMP.Queries.Epoch
