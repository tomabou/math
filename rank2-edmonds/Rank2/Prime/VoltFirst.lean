import Rank2.Prime.VoltWalk

/-! Stop at the first conflicting extension. Only the affected prefix needs a weighted query. -/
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


def front (fail : Fin m → Test d m) (ok : Test d m) :
    (n : ℕ) → n ≤ m → Test d m
  | 0,_ => ok
  | n+1,hn =>
    let i : Fin m := ⟨m-(n+1), by omega⟩
    .cond (consistent d i) (front fail ok n (Nat.le_of_succ_le hn)) (fail i)

variable {fail : Fin m → Test d m} {ok : Test d m} {R : PrimeReply m K → Prop}

theorem front_ok (hr : Ready g h z W) (ht : (2:K) = 0)
    (hf : ∀ i : Fin m, stable W p σ f i.val → (∃ j, clash W p σ f i j) →
      Yields g (fail i) ((((z,W),p,q),σ,τ),f) R w l)
    (hs : stable W p σ f m → Yields g ok ((((z,W),p,q),σ,τ),f) R w l)
    (hh : roof 4096 h ≤ l)
    (n : ℕ) (hn : n ≤ m) (ha : stable W p σ f (m-n)) :
    Yields g (front fail ok n hn) ((((z,W),p,q),σ,τ),f) R (n*(m*4100+2)+w) l := by
  induction n with
  | zero => simpa only [front,Nat.zero_mul,Nat.zero_add] using hs ha
  | succ n ih =>
    let i : Fin m := ⟨m-(n+1), by omega⟩
    rw [front,Nat.succ_mul]
    apply Yields.weaken (w:=m*4100+1+(1+(n*(m*4100+2)+w))) (h:=max (roof 4096 h) l)
      _ (by omega) (max_le hh le_rfl)
    apply Yields.cond (consistent_ok hr ht f p q σ τ i)
    · intro h'
      apply ih
      intro j hj
      by_cases he : j = i
      · exact he.symm ▸ h'
      exact ha j (by have : j.val ≠ m-(n+1) := fun hz => he (Fin.ext hz);omega)
    intro h'
    have he : ∃ j, clash W p σ f i j := by simpa using h'
    exact (hf i ha he).weaken (Nat.le_add_left ..) le_rfl

def inspect (fail : Fin m → Test d m) (ok : Test d m) :=
  front fail ok m le_rfl

theorem inspect_ok (hr : Ready g h z W) (ht : (2:K) = 0)
    (ho : Order W o σ τ μ) (hg : Naji.Prime (Edge W))
    (hf : ∀ i : Fin m, stable W p σ f i.val → (∃ j, clash W p σ f i j) →
      Executes T g h n (fail i) ((((z,W),p,q),σ,τ),f) R)
    (hs : Exact W (radii W p) f → Executes T g h n ok ((((z,W),p,q),σ,τ),f) R) :
    Executes T g h (1+n) (inspect fail ok) ((((z,W),p,q),σ,τ),f) R := by
  have he := T.slope h (Nat.le_add_left n 1)
  have hu : roof 4096 h ≤ T.horizon (1+n) h :=
    (T.static (by decide : 4096 ≤ allowance)).trans (T.slope _ (Nat.le_add_right 1 n))
  have hw : m*(m*4100+2) ≤ T.time := by
    apply le_trans _ T.work
    unfold area allowance
    nlinarith [Nat.zero_le m,Nat.zero_le (m*m)]
  rw [Executes,T.limit_add,T.limit_one]
  apply Yields.weaken _ (Nat.add_le_add_right hw _) le_rfl
  apply front_ok hr ht _ _ hu
  · rw [Nat.sub_self];exact fun _ h => (Nat.not_lt_zero _ h).elim
  · exact fun i hi hh => Yields.weaken (hf i hi hh) le_rfl he
  intro hh
  exact Yields.weaken (hs (fun i j => local_exact ht ho hg hh (ho.lt i) (ho.lt j))) le_rfl he

end Voltage

end Scan

end Rank2.Prime
