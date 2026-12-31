import Rank2.UniformForest.InteriorMass
import Rank2.UniformForest.InteriorScale
import Rank2.UniformForest.InteriorIssued

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue OnlineAssets

namespace Binder
variable (z : Guard (Binder A m d p))
    (h : ∀ k hk, OnlineAssets.Service (z.spec.g k hk) c t)
    (v : Reader z.spec.q.base c a) (e : EC z.spec.Z c a)
    (x : EC z.spec.q.center c a)
    (l : Layout z.spec.Y) (o : Report z.spec.Y)
    (u : Lists l o) (pin : Pins z.spec.X)
    (hd : 15 ≤ d) (hc : 65536+4*a ≤ c)
    (ha : a+2*levels m+48 ≤ c)
    {E : Engine d m (Channel p)}
    {l₀ : Travel.Rules m p}
    {scale maxTests depth : ℕ}
    (b₀ : Book o)


structure Cargo (z : Guard (Binder A m d p)) (o : Report z.spec.Y)
    (b₀ : Book o) (hd : 15 ≤ d) (c : ℕ) where
  bill : Run Unit
  scale : ℕ
  multiplier : scale = o.view.scale
  jobs : Travel.Jobs ((b₀.view A).wire A) m p c 34
  listed : Travel.Jobs.view jobs = (b₀.view A).jobs z.spec.X hd z.spec.Z z.spec.q.center

abbrev bag (m : ℕ) := Lists.tax m + 64*(25548*m+32*m+16)

@[noinline,nospecialize] def prepare :
    Cargo z o b₀ hd c :=
  let i := generate z e x l o u b₀ pin hd hc ha
  let q := u.scale
  ⟨⟨(), q.work+64*(Items.measure i+32*m+16),q.peak⟩,
   q.val,u.paid_scale.val,i,Items.jobs_view u b₀ pin hd e x hc ha⟩

theorem charge :
    OnlineLocal.Charge (prepare z e x l o u pin hd hc ha b₀).bill (bag m) := by
  refine ⟨?_,Nat.eq_zero_of_le_zero u.paid_scale.peak⟩
  unfold prepare bag
  dsimp only
  refine Nat.add_le_add u.paid_scale.work (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _))
  rw [Items.measure_eq,generate,Items.jobs_view]
  exact Nat.add_le_add_right (Items.cap b₀ hd) _

end Binder

end Rank2.UniformForest.Interior
