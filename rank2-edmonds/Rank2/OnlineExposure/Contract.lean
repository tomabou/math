import Rank2.Internal.StarContract
import Rank2.Online.Program

set_option autoImplicit false
namespace Rank2.OnlineExposure
open Online
open Internal Internal.Cut Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


/-- A uniform procedure for all dimensions on which exposure can be requested. -/
abbrev Plan := ∀ d m, 5 ≤ m → Exposer d m

abbrev Executes (f : Plan) (c a : ℕ) :=
  ∀ d m hm, EC (f d m hm) c a

def Rated (f : Plan) (ε : ℝ) : Prop :=
  ∃ (l : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d m (hm : 5 ≤ m),
    l*width m^2 ≤ d → ∃ w, ExposeCorrect (f d m hm) w P ∧
      (w:ℝ) ≤ D*(width m:ℝ)^(5/2+ε)

def Ready (ε : ℝ) : Prop :=
  ∃ (f : Plan) (c a : ℕ), Rated f ε ∧ Nonempty (Executes f c a)

theorem ordinary {ε : ℝ} (h : Ready ε) : ExposeSpeed ε := by
  obtain ⟨f,_,_,⟨l,D,P,hD,hs⟩,_⟩ := h
  exact ⟨l,D,P,hD,fun d m hm hd => ⟨f d m hm,hs d m hm hd⟩⟩

end Rank2.OnlineExposure

