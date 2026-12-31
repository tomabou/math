import Rank2.Forest.Services
import Rank2.UniformForest.Recipe
import Rank2.OnlineInner.Contract

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineAssets
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Circuit.Palette Polynomial
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t l u M : ℕ} {ε D : ℝ} {P Q : ℕ[X]} {f : Epoch.Rates}
    {T : Epoch.Assets f d m p}

structure Tools (q : Tool m k J) (c : ℕ) where
  sq : EC q.sq c 128
  tall : EC q.tall c 128
  wide : EC q.wide c 128
  inv : EC q.inv c 128

structure Runner (E : Engine d m J) (c : ℕ) where
  jump : ∀ s, Tools (E.jump s) c
  merge : ∀ s u, EC (E.merge s u) c 128

structure Service (r : Inner.Suite d k) (c t : ℕ) where
  tell : EC r.tell c t
  showAt : EC r.showAt c t
  kernel : Tools r.kernel c

structure Program (T : Epoch.Assets f d m p) (c t : ℕ) where
  engine : Runner T.engine c
  jobs : ∀ k hk, Service (T.jobs k hk) c t
  radix : ℕ
  min : 2 ≤ radix
  wake : T.wake = UniformForest.Activation.recipe d m radix

@[macro_inline] def Tools.mono {q : Tool m k J} (e : Tools q c) (hc : c ≤ n) :
    Tools q n :=
  ⟨e.sq.mono hc le_rfl,e.tall.mono hc le_rfl,e.wide.mono hc le_rfl,
    e.inv.mono hc le_rfl⟩

@[macro_inline] def Runner.mono {E : Engine d m J} (e : Runner E c) (hc : c ≤ n) :
    Runner E n :=
  ⟨fun s => (e.jump s).mono hc,fun s u => (e.merge s u).mono hc le_rfl⟩

@[macro_inline] def Service.mono {r : Inner.Suite d k} (q : Service r c t)
    (hc : c ≤ n) (ht : t ≤ u) : Service r n u :=
  ⟨q.tell.mono hc ht,q.showAt.mono hc ht,q.kernel.mono hc⟩

@[macro_inline] def Program.mono (q : Program T c t)
    (hc : c ≤ n) (ht : t ≤ u := by exact le_rfl) : Program T n u :=
  ⟨q.engine.mono hc,fun k hk => (q.jobs k hk).mono hc ht,q.radix,q.min,q.wake⟩

end Rank2.OnlineAssets

