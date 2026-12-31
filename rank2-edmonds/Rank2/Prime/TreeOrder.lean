import Rank2.Prime.PlateCheck
import Rank2.Internal.Queue
import Rank2.Internal.BagWeb

/-! A single spanning tree and an order with connected prefixes. -/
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


omit [DecidableEq K] in
theorem graph (hg : Naji.Prime (Edge W)) : Bag.Graph (Edge W) := by
  refine ⟨fun _ _ => ⟨hg.symm,hg.symm⟩,hg.irref,?_⟩
  rintro S ⟨i,hi⟩ ⟨j,hj⟩
  by_contra hh
  exact hj (edge_induct hg (u := fun k => k ∈ S) (fun k l e hk => by
    by_contra hl; exact hh ⟨k,hk,l,hl,e⟩) hi j)

structure Order (W : Cells m K) (o : Fin m) (σ τ : Fin m → Fin m) (μ : Fin m → ℕ)
    : Prop extends Planted W o τ μ where
  slot : ∀ i, μ (σ i) = i.val

omit [DecidableEq K] in
theorem Order.onto (ho : Order W o σ τ μ) : Function.Surjective σ := by
  apply Finite.surjective_of_injective
  intro i j he
  exact Fin.ext (by rw [←ho.slot i,he,ho.slot])

omit [DecidableEq K] in
theorem Order.lt (ho : Order W o σ τ μ) (i : Fin m) : μ i < m := by
  obtain ⟨a,rfl⟩ := ho.onto i
  rw [ho.slot]; exact a.isLt

def order (d : ℕ) (o : Fin m) : Code (Source d m) (Refs m) :=
  .seq (Star.Scout.table adjacentF) (Cut.Queue.order o)

theorem order_ok (hr : Ready g h z W) (hg : Naji.Prime (Edge W)) (p q : Fin m → Fin m) (o : Fin m) :
    Executes T g h 1 (order d o) ((z,W),p,q) (fun a => ∃ μ, Order W o a.1 a.2 μ) := by
  have he : Star.Scout.Rules g (adjacentF (d:=d)) ((z,W),p,q) (Edge W) 64 (roof 64 h) :=
    adjacent_ok hr p q
  obtain ⟨r,σ,hr,hσ,hc⟩ := Cut.Queue.order_ok g o (Bag.graph_linked (graph hg))
  have hh : Order W o σ r.parent r.rank :=
    ⟨⟨fun i hi => r.step i (hr.symm ▸ hi)⟩,hσ⟩
  have hf := he.table.seq hc
  apply Billed.gives (y := (σ,r.parent)) _ (show ∃ μ, Order W o σ r.parent μ from ⟨r.rank,hh⟩)
  apply Billed.first T hf
  · apply le_trans _ T.work
    unfold Star.Scout.tableW Cut.Queue.traceW area allowance
    nlinarith [Nat.zero_le m,Nat.zero_le (m*m)]
  exact max_le (T.static (by decide)) (Nat.zero_le _)

end Scan

end Rank2.Prime
