import Rank2.Prime.VoltForm

/-! The additive potential needs one array update per vertex. There is no rational gauge in this branch. -/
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


def walk (d : ℕ) : (n : ℕ) → n ≤ m → Code (Rooted d m) (Point m)
  | 0,_ => .tab (fun _ => .lit false)
  | n+1,hn => .keep (walk d n (Nat.le_of_succ_le hn)) (writeF ⟨n,hn⟩)

theorem walk_ok (hr : Ready g h z W) (ht : (2:K) = 0)
    (ho : Order W o σ τ μ) (p q : Fin m → Fin m) (n : ℕ) (hn : n ≤ m) :
    Yields g (walk d n hn) (((z,W),p,q),σ,τ) (Agrees W p τ o μ n)
      (m*4+n*4096) (roof 4096 h) := by
  induction n with
  | zero =>
    have he := Cost.table (I := Fin m) (B := Scalar)
      (p := fun _ => .lit false) (v := fun _ => (0 : K))
      (fun _ => Atomic.cost (low_tree hr p q σ τ) (show cap (Code.lit (A:=Rooted d m) false) ≤ 2 from le_rfl) rfl)
    rw [Fintype.card_fin] at he
    exact ⟨_,he.weaken (by omega) (Nat.mul_le_mul_right _ (by decide)),
      fun _ he => (Nat.not_lt_zero _ he).elim⟩
  | succ n ih =>
    obtain ⟨f,hc,hf⟩ := ih (Nat.le_of_succ_le hn)
    have hd := hc.keep (write_ok hr ht f p q σ τ ⟨n,hn⟩)
    exact ⟨_,hd.weaken (by omega) (by omega),advance ho hf ⟨n,hn⟩ rfl⟩

def potential (d m : ℕ) := walk (m := m) d m le_rfl

theorem potential_ok (hr : Ready g h z W) (ht : (2:K) = 0)
    (ho : Order W o σ τ μ) (p q : Fin m → Fin m) :
    Executes T g h 1 (potential d m) (((z,W),p,q),σ,τ) (Agrees W p τ o μ m) := by
  apply Executes.first T (walk_ok hr ht ho p q m le_rfl) _ (T.static (by decide))
  apply le_trans _ T.work
  unfold area allowance
  omega

def consistent (d : ℕ) (i : Fin m) : Code (Live d m) Flag :=
  Frag.every (fun j => opposite (clashF i j))

theorem consistent_ok (hr : Ready g h z W) (ht : (2:K) = 0) (f : Fin m → K)
    (p q σ τ : Fin m → Fin m) (i : Fin m) :
    Tests g (consistent d i) ((((z,W),p,q),σ,τ),f) (∀ j, ¬clash W p σ f i j)
      (m*4100+1) (roof 4096 h) := by
  have he := Tests.every (fun j => (clash_ok hr ht f p q σ τ i j).opposite)
  rw [Fintype.card_fin] at he
  exact he

end Voltage

end Scan

end Rank2.Prime
