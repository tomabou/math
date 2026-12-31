import Rank2.OnlineCache.Primary
import Rank2.OnlineCache.Terminal

/-! Simultaneous updates of the two primary cache tables and the
first update of the right cache. New pivots are charged once. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.OnlineCache
open Forest Forest.Cup OnlineDelay
open Code Run Internal Polynomial Transfer Meso Meso.Delay Stripe
open scoped Classical

variable {I T K : Type} [Fintype I] [Fintype T]
    {m n p s a b c d w u H h : ℕ} [Field K] [DecidableEq K]

def main_reset (ks : Option (Chips m b d w u H)) (hr : Room m n p b d w H) (hs : s ≤ m)
    (hi : Fintype.card I ≤ 4*b) (ht : Fintype.card T ≤ 4*b)
    (q : Handler m n p a) (Y Z : Memory m p) (e : I → Line m) (r : T → Line m) :
    Cup.Reset m n p a s Y Z e r :=
  match ks with
  | none => (Cup.main_reset hr hs hi ht q Y Z e r).choose
  | some o => primary d s o.update q Y Z e r

theorem main_reset_ok (ks : Option (Chips m b d w u H)) (hr : Room m n p b d w H) (hs : s ≤ m)
    (hi : Fintype.card I ≤ 4*b) (ht : Fintype.card T ≤ 4*b)
    (q : Handler m n p a) (Y Z : Memory m p) (e : I → Line m) (r : T → Line m) :
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
      (A : Held m n p a K) (F : Change m n p s K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
      (S : Mid m K) (σ : Fin s ↪ Fin m) (x y : Fin m → K)
      (c : ℕ) (D ε : ℝ) (P Q : ℕ[X]),
      Fresh q g h A F L C R S σ x y c b d w H D ε P Q →
      Meets ((main_reset ks hr hs hi ht q Y Z e r).run (height g) (A,F,pack Y e L C))
        (pack Z r (moveL C S L) (advance C S)) (pay c d w s (main Z r \ main Y e).card)
        (Q.eval (h+H+m)) := by
  cases ks with
  | none => exact (Cup.main_reset hr hs hi ht q Y Z e r).choose_spec
  | some o => exact primary_ok hr hs hi ht o.renew q Y Z e r

def right_reset (ks : Option (Chips m b d w u H)) (hr : Room m n p b d w H) (hs : s ≤ m)
    (hi : Fintype.card I ≤ 8*b) (ht : Fintype.card T ≤ 8*b)
    (q : Handler m n p a) (e : I → Fin p) (r : T → Fin p) :
    Code (Cup.State m n p a s (Terminal m e)) (Terminal m r) :=
  match ks with
  | none => (Cup.right_reset hr hs hi ht q e r).choose
  | some o => terminal d s o.update q e r

theorem right_reset_ok (ks : Option (Chips m b d w u H)) (hr : Room m n p b d w H) (hs : s ≤ m)
    (hi : Fintype.card I ≤ 8*b) (ht : Fintype.card T ≤ 8*b)
    (q : Handler m n p a) (e : I → Fin p) (r : T → Fin p) :
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
      (A : Held m n p a K) (F : Change m n p s K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
      (S : Mid m K) (σ : Fin s ↪ Fin m) (x y : Fin m → K)
      (c : ℕ) (D ε : ℝ) (P Q : ℕ[X]),
      Fresh q g h A F L C R S σ x y c b d w H D ε P Q →
      Meets ((right_reset ks hr hs hi ht q e r).run (height g) (A,F,packRight e R))
        (packRight r (moveR C S R)) (pay c d w s (cols r \ cols e).card)
        (Q.eval (h+H+m)) := by
  cases ks with
  | none => exact (Cup.right_reset hr hs hi ht q e r).choose_spec
  | some o => exact terminal_ok hr hs hi ht o.renew q e r

end Rank2.OnlineCache
