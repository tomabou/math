import Rank2.Prime.VoltBlock

/-! Full charts in characteristic two. The witness branch calls the weighted search only once. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}
variable {p q τ σ : Fin m → Fin m}
variable {μ : Fin m → ℕ}
namespace Voltage
open Two
variable {f r : Fin m → K} {c : K}
variable {S : Set (Fin m)}
open scoped Classical


def witness (E : Supply d m) : TestTree d m :=
  .keep (potential d m) (inspect (block E) (check E m))

def testOnly (E : Supply d m) : TestTree d m :=
  .keep (potential d m) (inspect (fun _ => stop E.o) (pass E.o))

theorem witness_ok (hh : Naji.Homogeneous) (hc : Naji.Circle)
    (ha : Available E T true) (hr : Ready g h z W) (ht : (2:K) = 0)
    (ho : Order W o σ τ μ) (hw : Rich W) (hp : Anchors W p q)
    (hm : Magnitude W (radii W p) c) (hs : Spread W) :
    Executes T g h 55 (witness E) (((z,W),p,q),σ,τ) (Check W 5 (Shadow W)) := by
  apply (potential_ok (T := T) hr ht ho p q).keep (l := 54)
  intro f hd _
  have hr' := hr.raised T 1
  apply inspect_ok (n := 53) hr' ht ho hw.prime
  · exact fun _ => block_ok ha hr' ht ho hw hp hm hs hd
  intro he
  have he' : ExactOn W (radii W p) f (past μ m) := fun _ _ _ _ e => he e
  apply Executes.mono (n := 8) _ (by decide)
  apply (check_ok ha hr' ht ho hw.standard hw.full hm hw.straight he').imp
  intro y hy
  apply hy.imp
  intro h
  exact (Two.solve hh hc hw.prime ht hw.standard hm hw.straight he
    (fun i j k => h (ho.lt i) (ho.lt j) (ho.lt k))).1

theorem testOnly_ok (hr : Ready g h z W) (ht : (2:K) = 0)
    (ho : Order W o σ τ μ) (hw : Standard W) (hg : Naji.Prime (Edge W))
    (hp : Anchors W p q) (hf : Full W) (hm : Magnitude W (radii W p) c) (hs : Straight W) :
    Executes T g h 3 (testOnly E) (((z,W),p,q),σ,τ)
      (Check W 6 (∃ f, Exact W (radii W p) f)) := by
  apply (potential_ok (T := T) hr ht ho p q).keep (l := 2)
  intro f hd _
  have hr' := hr.raised T 1
  apply inspect_ok (n := 1) hr' ht ho hg
  · exact fun _ hv h' => decline _ (impossible ht ho hg hw hf hp hm hs hd hv h')
  intro he
  exact accept _ ⟨f,he⟩

end Voltage

end Scan

end Rank2.Prime
