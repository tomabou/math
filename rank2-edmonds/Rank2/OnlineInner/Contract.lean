import Rank2.OnlineExposure.Contract
import Rank2.Internal.Decision

set_option autoImplicit false
namespace Rank2.OnlineInner
open Online
open Internal Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


structure Plan where
  tell : ∀ d k, Internal.Decision.Solver d k
  showAt : ∀ d k, Internal.Solver d k

structure Executes (f : Plan) (c a : ℕ) where
  tell : ∀ d k, EC (f.tell d k) c a
  showAt : ∀ d k, EC (f.showAt d k) c a

def Tells (f : Plan) (ε : ℝ) : Prop :=
  ∃ (l : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d m,
    l*width m^2 ≤ d → ∃ w, Internal.Decision.Correct (f.tell d m) w P ∧
      (w:ℝ) ≤ D*(width m:ℝ)^(9/4+ε)

def Shows (f : Plan) (ε : ℝ) : Prop :=
  ∃ (l : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d m,
    l*width m^2 ≤ d → ∃ w, Internal.Correct (f.showAt d m) w P ∧
      (w:ℝ) ≤ D*(width m:ℝ)^(5/2+ε)

def Ready (ε : ℝ) : Prop :=
  ∃ (f : Plan) (c a : ℕ), Tells f ε ∧ Shows f ε ∧ Nonempty (Executes f c a)

theorem ordinary {ε : ℝ} (h : Ready ε) : Internal.Decision.Speed ε ∧ Internal.Speed ε := by
  obtain ⟨f,_,_,⟨l,D,P,hD,hs⟩,⟨k,E,Q,hE,ht⟩,_⟩ := h
  exact ⟨⟨l,D,P,hD,fun d m hd => ⟨f.tell d m,hs d m hd⟩⟩,
    ⟨k,E,Q,hE,fun d m hd => ⟨f.showAt d m,ht d m hd⟩⟩⟩

end Rank2.OnlineInner

