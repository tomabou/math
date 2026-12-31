import Rank2.OnlinePhase.Reserve

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePhase
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Epoch.Loop UniformForest OnlineAssets OnlineSchedule
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s p t v l u r : ℕ} {f : Rates} {j : Design m n p} {U : Assets f d m p}


open OnlineLocal.StationRun

/-- The only forest-entry interface needed by the upper scheduling proof. -/
abbrev Provider (c t q : ℕ) :=
  ∀ d m n p (f : Guard Rates) (T : Guard (Assets f.spec d m p))
    (j : Guard (Design m n p)), Program T.spec c t → Blueprint f.spec j.spec c t →
      Begin T.spec j.spec (q*span m) (q*reserve m)

def Provided := ∀ c t, ∃ q, Nonempty (Provider c t q)

@[noinline,nospecialize] def evaluate {q : ℕ} (e : Provider c t q) :
    Evaluation c t (q+2048) where
  execute d m n p f T j u b := reservePhase (e d m n p f T j u b)
  localStep d m p f T j u b := reserveStep (e d m 0 p f T j u b)

theorem implements (hp : Provided) : ∀ c t, ∃ q, Nonempty (Evaluation c t q) := by
  intro c t
  obtain ⟨q,⟨e⟩⟩ := hp c t
  exact ⟨_,⟨evaluate e⟩⟩

end Rank2.OnlinePhase

