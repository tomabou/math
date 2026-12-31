import Rank2.OnlineMicro.Evaluate
import Rank2.Forest.Tentative
import Rank2.UniformForest.Travel

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineMicro
open Online
open Forest Forest.Circuit Forest.Micro Internal Internal.Frag
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t r : ℕ} {Z : Code A (Point d)} {X : Code A (Point m)}
  {q : Circuit.Reader A (Key m J T)}

open UniformForest.Travel

@[macro_inline] def positionEC (hd : 15 ≤ d) (z : EC Z c t) (x : EC X c t)
    (i j : Fin m) (v : Choice) (hc : 32+t ≤ c) :
    EC (Micro.position hd Z X i j v) c 32 := by
  emit_ec [z,x]

def sites (i j : Fin m) := if i = j then [i] else [i,j]

theorem distinct (i j : Fin m) : (sites i j).Nodup := by
  unfold sites
  split <;> simp [*]

theorem listed (i j k : Fin m) : k ∈ sites i j ↔ pairMask i j k = true := by
  unfold sites
  split <;> simp [pairMask, *]

@[macro_inline] def payload (hd : 15 ≤ d) (z : EC Z c t) (x : EC X c t)
    (u : Request m (Channel p) Unit) (hc : 65536+4*t ≤ c) :
    Payload (u.job hd Z X) c 32 :=
  ⟨fun k => decide (k = u.i ∨ k = u.j),rfl,sites u.i u.j,distinct u.i u.j,listed u.i u.j,
    [.single u.rule],rfl,positionEC hd z x u.i u.j u.choice (by omega)⟩

@[noinline,nospecialize] def makeItem (g : Guard (Code A (Point d))) (h : Guard (Code A (Point m)))
    (hd : 15 ≤ d) (z : EC g.spec c t) (x : EC h.spec c t)
    (u : Request m (Channel p) Unit) (hc : 65536+4*t ≤ c) :
    Item A m p c 32 :=
  ⟨Guard.wrap (u.job hd g.spec h.spec),by rw [Guard.spec_wrap];exact payload hd z x u hc⟩

@[macro_inline] def job (hd : 15 ≤ d) (z : EC Z c t) (x : EC X c t)
    (u : Request m (Channel p) Unit) (hc : 65536+4*t ≤ c) :
    Item A m p c 32 :=
  makeItem (Guard.wrap Z) (Guard.wrap X) hd (z.adjust (Guard.spec_wrap _).symm)
    (x.adjust (Guard.spec_wrap _).symm) u hc

theorem job_view (hd : 15 ≤ d) (z : EC Z c t) (x : EC X c t)
    (u : Request m (Channel p) Unit) (hc : 65536+4*t ≤ c) :
    Item.view (job hd z x u hc) = u.job hd Z X := by
  simp only [Item.view,job,makeItem,Guard.spec_wrap]

end Rank2.OnlineMicro

