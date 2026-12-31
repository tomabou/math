import Rank2.OnlineBristle.Index

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Elim Code Run Forest.Space Forest.Bristle OnlineThin Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {p : ℕ} {D ε : ℝ} {P : ℕ[X]} {C : UniformMM.Config}

def Offers (C : UniformMM.Config) (D ε : ℝ) (P : ℕ[X]) :=
  ∀ {m p : ℕ} {I : Type} [Fintype I] [Address I] [DecidableEq I] {A : Wire} {Y : Memory m p}
    {e : I → Line m} {y : Bank A I (Line m)} {k : ℕ}
    (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (x : A K) (h : ℕ)
    (M : Matrix I (Line m) K), Reduced e M → Delivers g y x M 4 h → 2 ≤ h →
    Selects g (indexOn C Y e y (Ballot.targets Y k)) x (Certified Y k e M)
      (2*m*Fintype.card I+Fintype.card I*capacity D ε m k) (P.eval (m+k+h))

theorem available (he : 0 < ε) :
    ∃ (C : UniformMM.Config) (D : ℝ) (P : ℕ[X]), 0 < D ∧ Offers C D ε P := by
  obtain ⟨C,G,D,hd,hg⟩ := ready he
  obtain ⟨P,hp⟩ := Bristle.height_poly G
  exact ⟨C,D+80,P,by positivity,
    fun {_ _ _ _ _ _ _ _ _ _ _} _ _ _ _ _ _ _ => index_ok hd he hg hp⟩

end Rank2.OnlineBristle

