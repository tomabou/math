import Rank2.OnlineAssets.Kernels
import Rank2.OnlineSchedule.Compute

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineAssets
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Polynomial Forest.Epoch
open OnlineSchedule (Supply)
open UniformForest.Activation (recipe)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t l u M : ℕ} {ε D : ℝ} {P Q : ℕ[X]} {f : Epoch.Rates}
    {T : Epoch.Assets f d m p}

abbrev Plans (f : Rates) (l : ℕ) :=
  ∀ d m p : ℕ, p ≤ 4*width m → l*width m^2 ≤ d → Assets f d m p

structure Stock (f : Rates) (l c t a b : ℕ) where
  supply : Supply f c t
  plans : Guard (Plans f l)
  program : ∀ d m p hp hd, Program (plans.spec d m p hp hd) a b

def Available (η : ℝ) : Prop :=
  ∃ (f : Rates) (l c t a b : ℕ), f.η = η ∧ Nonempty (Stock f l c t a b)

structure Family (l : ℕ) where
  rates : Rates
  plans : Plans rates l
  inner : OnlineInner.Plan
  fuse : OnlineMerge.Fuse

structure Prepared (g : Family l) (R : UniformMM.Config) (k L : ℕ) : Prop where
  engine : ∀ d m p hp hd, (g.plans d m p hp hd).engine = makeEngine R g.fuse d m p (L*width m)
  jobs : ∀ d m p hp hd, (g.plans d m p hp hd).jobs = catalogue R g.inner d m
  wake : ∀ d m p hp hd, (g.plans d m p hp hd).wake = recipe d m k

@[noinline,nospecialize] def stock (g : Guard (Family l)) (R : UniformMM.Config)
    (k L : ℕ) (hk : 2 ≤ k) (hs : Supply g.spec.rates c t) (h : Prepared g.spec R k L)
    (hi : OnlineInner.Executes g.spec.inner a b) (hp : OnlineMerge.PairEC g.spec.fuse) :
    Stock g.spec.rates l c t (a+8192) b := by
  refine ⟨hs,Guard.wrap g.spec.plans,?_⟩
  rw [Guard.spec_wrap]
  intro d m p hh hd
  refine ⟨?_,?_,k,hk,h.wake ..⟩
  · rw [h.engine]
    exact (makeRunner R hp d m p (L*width m)).mono (Nat.le_add_left ..)
  intro i hk
  rw [h.jobs]
  exact service R hi d m i hk

end Rank2.OnlineAssets

