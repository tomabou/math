import Rank2.UniformForest.InteriorBinder
import Rank2.UniformForest.InteriorShort

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open OnlineAssets Queue
variable {g : Inner.Catalogue d m}
    {D : Depot A m (Channel p) Unit} {X : Pointers Y.forest.active p}
    {l : Layout Y} {o : Report Y}

@[macro_inline] def packed (h : ∀ k hk, OnlineAssets.Service (g k hk) c t)
    (v : Reader D.base c a) (e : EC Z c b) (u : Lists l o)
    (x : Pins X) (hc : a+4096 ≤ c) :
    FF' (Inner.pack Z D g Y.forest o.view.reply.chosen (o.view.columns X))
      (Crate.view (o:=o) A) (c+3) (Crate.budget m b t) :=
  Guard.call (P:=fun y : Binder A m d p =>
    (∀ k hk, OnlineAssets.Service (y.g k hk) c t) → Reader y.q.base c a →
    EC y.Z c b → ∀ l : Layout y.Y, ∀ o : Report y.Y, Lists l o →
    Pins y.X → a+4096 ≤ c →
    FF' (Inner.pack y.Z y.q y.g y.Y.forest o.view.reply.chosen (o.view.columns y.X))
      (Crate.view (o:=o) A) (c+3) (Crate.budget m b t)) Binder.packed
    ⟨Z,D,Y,X,g⟩ h v e l o u x hc


/-- Keep the shape of a logical vault opaque to the code generator.
Its matching physical type will be synthesized separately. -/
noncomputable def Crate.sealedView (A : Wire) (r : Crate o) :
    Inner.Storage Y.forest o.view.reply.chosen :=
  (Guard.wrap (Crate.view A r)).spec

theorem Crate.sealedView_eq (A : Wire) :
    Crate.sealedView (o:=o) A = Crate.view (o:=o) A :=
  funext fun _ => Guard.spec_wrap _

@[macro_inline] def delivered (h : ∀ k hk, OnlineAssets.Service (g k hk) c t)
    (v : Reader D.base c a) (e : EC Z c b) (u : Lists l o)
    (x : Pins X) (hc : a+4096 ≤ c) :
    FF' (Inner.pack Z D g Y.forest o.view.reply.chosen (o.view.columns X))
      (Crate.sealedView (o:=o) A) (c+3) (Crate.budget m b t) := by
  rw [Crate.sealedView_eq]
  exact packed h v e u x hc

structure Book (o : Report Y) where
  short : Lists.Replies Y o.exterior
  long : Crate o

namespace Book
noncomputable def view (A : Wire) (u : Book o) : o.view.Book :=
  ⟨u.short.answer,Crate.sealedView A u.long⟩

abbrev budget (m t a : ℕ) := Lists.shortW m+(Crate.budget m a t+2+1)+1

@[macro_inline] def issue (h : ∀ k hk, OnlineAssets.Service (g k hk) c t)
    (v : Reader D.base c a) (e : EC Z c a) (u : Lists l o)
    (x : Pins X) (hd : 15 ≤ d) (hc : 65536+4*a ≤ c) :
    FF' (Visit.issue o.view X hd Z D g) (view (o:=o) A)
      (c+3) (budget m t a) := by
  refine ((Lists.respond hd e v l o.exterior hc).mono
    (Nat.le_add_right _ 3) le_rfl).bind ?_
  intro z
  refine (delivered h v e u x (by omega)).bind (b':=2) ?_
  intro r
  exact FF'.send (view:=view A) (⟨z,r⟩ : Book o) EC.arg

end Book
end Rank2.UniformForest.Interior
