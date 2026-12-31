import Rank2.OnlineDelay.Contract
import Rank2.UniformForest.Display

/-! The query functions use the actual integer indices with the
ambient order. A proof argument is never the source of an index. -/
set_option autoImplicit false
namespace Rank2.OnlineDelay
open Forest Meso Meso.Delay OnlineRect Internal Online Polynomial
variable {m n p a : ℕ}

structure Access (q : Handler m n p a) (c t : ℕ) where
  center : EC q.depot.center c t
  base : UniformForest.Reader q.depot.base c t
  display : UniformForest.Display q.depot c t
  left : ∀ (I : Type) [Fintype I] [Address I] [Listing I], Listing.fee I ≤ 32 →
    ∀ e, EC (q.left I e) c t
  core : ∀ (I : Type) [Fintype I] [Address I] [Listing I], Listing.fee I ≤ 32 →
    ∀ e, EC (q.core I e) c t
  right : ∀ (I : Type) [Fintype I] [Address I] [Listing I], Listing.fee I ≤ 32 →
    ∀ e, EC (q.right I e) c t
  part : ∀ (s : ℕ) (I J : Type) [Fintype I] [Fintype J] [Address I] [Address J]
    [Listing I] [Listing J], Listing.fee I ≤ 32 → Listing.fee J ≤ 32 →
    ∀ e f, EC (q.part s I J e f) c t
  shift : ∀ s σ, EC (q.shift s σ) c t

structure Runs (f : Service) (c t : ℕ) where
  access : ∀ q m n p b d a, Access (f.access q m n p b d a) c t
  materialize : ∀ q m n p b s a, EC (f.materialize q m n p b s a) c t

def Ready (ε : ℝ) :=
  ∃ (f : Service) (c a k : ℕ) (D : ℝ) (P : ℕ[X]),
    Nonempty (Runs f c a) ∧ Correct f ε k D P

end Rank2.OnlineDelay
