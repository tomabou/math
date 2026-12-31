import Rank2.OnlineRect.Bound

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRect
open Online Online.Ordinal
open MM Forest.Stripe
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


/-- The scale is an integer supplied by the enclosing routine. -/
structure Kernel where
  base : UniformMM.Config
  scale : ℕ
  size : ℕ

namespace Kernel

variable (q : Kernel) (g : ℕ → ℕ)
    (I J T : Type) [Fintype I] [Fintype J] [Fintype T]

noncomputable def rows [Address I] [Address J] [Address T] : Product I J T :=
  stripOut g (product q.base q.scale (Fin q.size) J T)

noncomputable def cols [Address I] [Address J] [Address T] : Product I J T :=
  stripIn g (product q.base q.scale (Fin q.size) I T)

noncomputable def sum [Address I] [Address J] [Numbered T] (k : ℕ) : Product I J T :=
  contract (product q.base q.scale I J (Fin q.size)) k

variable [Address I] [Address J] [Address T] [Listing I] [Listing J] [Listing T]
  {a c : ℕ}

@[noinline, nospecialize] def rowsEC
    (hc : 4096 ≤ c)
    (hf : Listing.fee I+Listing.fee J+Listing.fee T ≤ 128) :
    EC (q.rows g I J T) c 1024 :=
  (runOut g q.base q.scale (by omega)).up (by omega)

@[noinline, nospecialize] def colsEC
    (hc : 4096 ≤ c)
    (hf : Listing.fee I+Listing.fee J+Listing.fee T ≤ 128) :
    EC (q.cols g I J T) c 1024 :=
  (runIn g q.base q.scale (by omega)).up (by omega)

@[noinline, nospecialize] def sumEC [Numbered T] (k : ℕ)
    (hc : 4096 ≤ c)
    (hf : Listing.fee I+Listing.fee J+Listing.fee T ≤ 128) :
    EC (q.sum I J T k) c 1024 :=
  (contractEC (Online.Ordinal.mul q.base q.scale
    (by simp only [Auto.feeFin];omega)) k (by omega)).up (by omega)

end Kernel

structure Outer (q : Kernel) (m b d w H : ℕ) : Prop where
  size : q.size = d
  cost : Budget m b d w
  valid : ∀ (J T : Type) [Fintype J] [Fintype T] [Address J] [Address T],
    Fintype.card J ≤ m → Fintype.card T ≤ b →
    Valid (product q.base q.scale (Fin d) J T) w H

structure Inner (q : Kernel) (m b d w H : ℕ) : Prop where
  size : q.size = d
  cost : Budget m b d w
  valid : ∀ (I J : Type) [Fintype I] [Fintype J] [Address I] [Address J],
    Fintype.card I ≤ m → Fintype.card J ≤ b →
    Valid (product q.base q.scale I J (Fin d)) w H

variable [Fintype I] [Fintype J] [Fintype T] [Address I] [Address J]
    {q : Kernel} {g : ℕ → ℕ}

theorem Outer.rows [Address T] (h : Outer q m b d w H) (hk : 0 < k)
    (hi : Fintype.card I ≤ k*d) (hj : Fintype.card J ≤ m) (ht : Fintype.card T ≤ b)
    (hg : g (Fintype.card I) = k) :
    Valid (q.rows g I J T) (77*k*w) (H+k) := by
  unfold Kernel.rows
  rw [h.size]
  exact (strip_ok (h.valid J T hj ht) h.cost hk hi hj ht hg).1.weaken
    (by ring_nf;omega) (by omega)

theorem Outer.cols [Address T] (h : Outer q m b d w H) (hk : 0 < k)
    (hi : Fintype.card I ≤ m) (hj : Fintype.card J ≤ k*d) (ht : Fintype.card T ≤ b)
    (hg : g (Fintype.card J) = k) :
    Valid (q.cols g I J T) (77*k*w) (H+k) := by
  unfold Kernel.cols
  rw [h.size]
  exact (strip_ok (h.valid I T hi ht) h.cost hk hj hi ht hg).2.weaken
    (by ring_nf;omega) (by omega)

theorem Inner.sum [Numbered T] (h : Inner q m b d w H) (hk : 0 < k)
    (hi : Fintype.card I ≤ m) (hj : Fintype.card J ≤ b) (ht : Fintype.card T ≤ k*d) :
    Valid (q.sum I J T k) (77*k*w) (H+k) := by
  unfold Kernel.sum
  rw [h.size]
  exact (contract_ok (h.valid I J hi hj) h.cost hk hi hj ht).weaken (by ring_nf;omega) le_rfl

end Rank2.OnlineRect

