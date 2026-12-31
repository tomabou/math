import Rank2.OnlineDelay.Display
import Rank2.OnlineDelay.Fees
import Rank2.OnlineDelay.Append

/-! All methods of the lazy service share an absolute online
multiplier and an absolute allowance. A profile is fixed by two
square schemes, an elimination scheme and the requesting kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Rank2.OnlineDelay
open Online OnlineRect Forest Forest.Stripe Meso Meso.Delay

def driver (V : UniformMM.Config) (z : Schemes) (q : Kernel) (m n p b d a : ℕ) :
    Access ((build V z).access q m n p b d a) 65537 22529 where
  center := (EC.seq .snd .fst).up (by decide)
  base := ⟨fun i => ((reader m n p a).slot i).mono (by decide) (by decide),by decide⟩
  display := paidScreens q m n p d a
  left _ _ _ _ h f :=
    columns q (steps d) (west m n p a) f n (Fintype.card_fin n) (fin_fee _) h
  core _ _ _ _ h f :=
    columns q (steps d) (center m n p a) f (m*2) (line_size m) (line_fee _) h
  right _ _ _ _ h f :=
    columns q (steps d) (east m n p a) f (m*2) (line_size m) (line_fee _) h
  part s _ _ _ _ _ _ _ _ h l e f :=
    (partIndexed V m n p b a s e f h l).up (by decide)
  shift s σ := setup (changeEC z q n p a d σ) (preload m n s a) (change_floor z q n p a d σ)

def runs (V : UniformMM.Config) (z : Schemes) :
    Runs (build V z) 65537 22529 where
  access := driver V z
  materialize q m n p b s a := (setup (totalEC q m n p b s a)
    (preload m n 0 a) (total_floor q m n p b s a)).up (by decide)

theorem ready {ε : ℝ} (hε : 0 < ε) : Ready ε := by
  obtain ⟨V,c,D,hD,hp⟩ := OnlineRect.parts hε
  obtain ⟨z,E,Z,hE,hm⟩ := moves hε
  obtain ⟨P,hz⟩ := space c Z
  exact ⟨build V z,65537,22529,cost,D+E,P,⟨runs V z⟩,correct hp hm hD hE hz⟩

end Rank2.OnlineDelay
