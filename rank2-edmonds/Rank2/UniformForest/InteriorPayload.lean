import Rank2.UniformForest.InteriorCoord

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue

namespace Trail

variable {X : Code A (Point m)} {S : Code A (Point (count B))}

@[macro_inline] def rules (hr : r.Fits B) (s : Path m)
    (f : Fin m → Bool) (hf : f=B)
    (z : Inner.Defect (count B)) (j : Fin p) : Travel.Rules m p :=
  bad s r.size (.inl j) (.inl j) (slot hr z.i) (slot hr z.j) z.tag ::
    tie s r (.inl j) (pin hr f hf z)

theorem rules_eq (hr : r.Fits B) (s : Path m) (hs : Exact s T)
    (f : Fin m → Bool) (hf : f=B)
    (z : Inner.Defect (count B)) (j : Fin p) :
    rules hr s f hf z j =
      (z.seal T (Component.points_cover B) j).guards .inl := by
  rw [rules,slot_eq,slot_eq,pin_eq,tie_eq hs hr]
  rw [bad_eq hs (Component.mem (Component.points_cover B) z.i)
    (Component.mem (Component.points_cover B) z.j) hr.card.ge]
  rfl

@[macro_inline] def payload (hr : r.Fits B) (s : Path m) (hs : Exact s T)
    (f : Fin m → Bool) (hf : f=B)
    (z : Inner.Defect (count B)) (j : Fin p)
    (x : EC X c a) (y : EC S c b) (hc : a+b+32 ≤ c) :
    Travel.Payload (z.job T (Component.points_cover B) j X S) c 32 where
  mask := f
  correct := hf
  sites := (names r).items
  once := by rw [listed hr];exact nodup_ordered _
  listed := by
    intro i
    rw [listed hr,mem_ordered,Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ _)
  rules := rules hr s f hf z j
  valid := rules_eq hr s hs f hf z j
  point := endpoint hr f hf x y hc

end Trail

namespace Items

@[macro_inline] def ofPayload {job : Travel.Work A m p} (q : Travel.Payload job c b) :
    Travel.Item A m p c b :=
  ⟨Guard.wrap job,by rw [Guard.spec_wrap];exact q⟩

theorem ofPayload_view {job : Travel.Work A m p} (q : Travel.Payload job c b) :
    (ofPayload q).view = job := Guard.spec_wrap _

end Items

end Rank2.UniformForest.Interior
