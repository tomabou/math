import Rank2.UniformForest.InteriorFeed
import Rank2.UniformForest.Columns

/-! The square move with a single extra column. No table of
witnesses or terminal-sized copies is built by this step. -/
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Circuit.Palette Code OnlineAssets
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {V : Desk A k Unit Unit k} {P : Inner.Kit k} {x : Code A (Point k)}

structure Stage (V : Desk A k Unit Unit k) (c t : ℕ) where
  center : EC V.center c t
  west : ∀ i j, EC (V.west i j) c t
  east : ∀ i j, EC (V.east i j) c t

namespace Stage

@[macro_inline] def before (e : Stage V c t) (B : Wire) :
    Stage (V.pull (Code.fst (B:=B))) c (t+2) :=
  ⟨(EC.fst.seq e.center).pad (by omega),fun i j => (EC.fst.seq (e.west i j)).pad (by omega),
    fun i j => (EC.fst.seq (e.east i j)).pad (by omega)⟩

@[macro_inline] def masked (e : Stage V c t) (s : Fin k ↪ Fin k)
    (y : EC x c b) (hc : 2*t+b+8 ≤ c) : EC (V.masked s x) c t :=
  Activation.replace s e.center
    (fun i => (y.atIdx i (by omega)).pad (by omega)) (by omega)
@[macro_inline] def shift (e : Stage V c t) (σ : Fin k → Fin k) (y : EC x c b)
    (hc : t+b+32 ≤ c) : EC (V.shift σ x) c 16 := by
  emit_ec [e.center,y]

@[macro_inline] def coreM (e : Stage V c t) (σ : Fin k → Fin k)
    (hc : t+16 ≤ c) : EC (.matrix (V.core σ)) c 16 := by
  have hz : ∀ i j, EC (V.core σ i j) c t := fun i j => e.west (atLine σ i) j
  emit_ec [hz]

@[macro_inline] def solve (e : Stage V c t) (σ : Fin k → Fin k)
    (y : EC x c b) (u : Tools P c) (hc : t+b+1024 ≤ c) : EC (V.solve σ x P) c 1024 := by
  emit_ec [e.shift σ y (by omega),e.coreM σ (by omega),u.sq,u.inv]

@[macro_inline] def westM (e : Stage V c t) (hc : t+16 ≤ c) :
    EC (.matrix V.west) c 16 := by
  have hz := e.west
  emit_ec [hz]

@[macro_inline] def eastM (e : Stage V c t) (hc : t+32 ≤ c) :
    EC (.matrix V.east) c 16 := by
  have hz := e.east
  emit_ec [hz]
@[macro_inline] def jump (e : Stage V c t) (σ : Fin k ↪ Fin k) (y : EC x c b)
    (u : Tools P c) (hc : 2*t+b+1024 ≤ c) :
    EC (V.jump σ x P) c (8192+t) := by
  emit_ec [e.masked σ y (by omega),e.solve σ y u (by omega),e.westM (by omega),
    e.eastM (by omega),e.coreM σ (by omega),u.sq,u.tall,u.wide]

variable {g : Code A (Point k)}

@[macro_inline] def slide (e : Stage V c t) (σ : Fin k ↪ Fin k) (y : EC g c b)
    (u : Tools P c) (hc : 2*t+b+2048 ≤ c) :
    EC (V.slide σ g P) c (8260+t) := by
  have he : EC (Code.tab fun i => Code.atIdx g (σ i)) c 2 :=
    EC.tab (fun i => y.atIdx (σ i) (by omega)) (show 0+(1+1) ≤ c by omega)
  exact (he.keep ((e.before (Point k)).jump σ EC.snd u (by omega))).pad
    (show 2+(8192+(t+2))+1 ≤ 8260+t by omega)

end Stage
end Rank2.UniformForest.Interior
