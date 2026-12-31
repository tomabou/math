import Rank2.Prime.VoltEntry

/-! Quadratic cost of the prefix instance, including all four entries of every two by two block. -/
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


def table (d m : ℕ) : Code (Prefix d m) (TableW m) :=
  .tab fun i => .tab fun j => .matrix (entry d i j)
def alphabet (d m : ℕ) : Code (Prefix d m) (Point d) :=
  .seq .fst (.seq .fst (.seq .fst (.seq .fst .fst)))

def raw (d m : ℕ) : Code (Prefix d m) (WeightInput d m) := .pair (alphabet d m) (table d m)

def tabW (m : ℕ) := m*(m*(Code.matCost 2 2 4096+2)+2)

omit [DecidableEq K] in
theorem low_data (hr : Ready g h z W) (ht : (2:K) = 0) (p q σ τ : Fin m → Fin m)
    (f : Fin m → K) (S : Set (Fin m)) :
    Low g h (Prefix d m) (data z W p q σ τ f S) :=
  ⟨low hr ht f p q σ τ,fun _ => trivial⟩

theorem table_ok (hl : Low g h (Prefix d m) (data z W p q σ τ f S)) :
    Cost g (table d m) (data z W p q σ τ f S) (units W (radii W p) f S)
      (tabW m) (roof 4096 h) := by
  let Y := units W (radii W p) f S
  have hc (i j : Fin m) :=
    Cost.matrix (M := Y i j) (p := entry d i j)
      (fun a b => Atomic.cost hl (entry_cap d i j a b) (entry_ok W z p q τ σ f S i j a b))
  have he := Cost.table (I := Fin m) (B := Table (Fin m) Star.Box)
    (v := Y) (p := fun i => .tab fun j => .matrix (entry d i j))
    (fun i => Cost.table (v := Y i) (p := fun j => .matrix (entry d i j)) (hc i))
  rw [Fintype.card_fin,Fintype.card_fin] at he
  exact he

theorem raw_ok (hr : Ready g h z W) (ht : (2:K) = 0) (p q σ τ : Fin m → Fin m)
    (f : Fin m → K) (S : Set (Fin m)) :
    Billed T g h 1 (raw d m) (data z W p q σ τ f S) (z,units W (radii W p) f S) := by
  have hl := low_data hr ht p q σ τ f S
  have hh : cap (alphabet d m) ≤ 4096 := by simp only [alphabet,cap]; decide
  have hc := Atomic.cost hl hh (y := z) rfl
  apply Billed.first T (hc.pair (table_ok hl)) _ (by rw [max_self]; exact T.static (by decide))
  apply le_trans _ T.work
  unfold tabW Code.matCost area allowance
  nlinarith [Nat.zero_le m,Nat.zero_le (m*m)]

def adapted (d m n : ℕ) : Code (Live d m) (WeightInput d m) :=
  .keep (mask d m n) (raw d m)

theorem adapted_ok (hr : Ready g h z W) (ht : (2:K) = 0) (ho : Order W o σ τ μ)
    (f : Fin m → K) (p q : Fin m → Fin m) (n : ℕ) :
    Billed T g h 2 (adapted d m n) ((((z,W),p,q),σ,τ),f)
      (z,units W (radii W p) f (past μ n)) := by
  have he := mask_ok (T := T) hr ht ho f p q n
  have hd := raw_ok (T := T) (hr.raised T 1) ht p q σ τ f (past μ n)
  have hh := Cost.keep he hd
  rw [Billed,show T.limit 2 = T.limit 1 + T.limit 1 from T.limit_add 1 1,
    show T.horizon 2 h = T.horizon 1 (T.horizon 1 h) from T.horizon_add 1 1 h]
  exact hh.weaken le_rfl (max_le (T.wide ..) le_rfl)

end Voltage

end Scan

end Rank2.Prime
