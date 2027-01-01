import FastLDMI.Tier.Clip.Descend

/-! # Read the endpoint-price interval of every small branch in the old schedule -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Tier
open Polar Arbor Traverse Inventory
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Book V K} {M N : Polar.Change V K} {Y Z : Bin V K}
  {u : Store V K} {D C : V → Prop} {v : Twig V K} {q : V → ℤ}
  {m n a b k : ℕ} {i j h : V} {l : ℤ} {f : V → K}
  {B : Bed V K} {c : V → Twig V K} {d : Disk V K}
  {x y : Traverse.State V K} {t : Policy} {w : Traverse.View V K}
  {r : Axis V} {s : Traverse.Entry V K} {α β : Fin k}
  {F : Stream.Jobs V K k} {z : Route.Locus t F}


theorem Proper.bound (g : Proper t.threshold x) (v : Traverse.Opened t x a b h l w)
    (d : ¬Focus.Wide t x h) : ShortRow (x.part h) h l w.row w.below.q := by
  have p := g.head v.fixed
  have y := Focus.ordinary v d
  cases v.disk with
  | ordinary tag mark =>
    rw [tag] at p
    cases p with
    | fork _ u => exact u (lt_of_not_ge d)
    | held a => exact (mark a).elim
  | packet => contradiction

theorem Proper.short (g : Proper t.threshold y) (d : Route.Step t x s y)
    (u : ¬Focus.big t s) :
    ShortRow (· ∈ s.item.scope) s.item.hub s.item.len s.item.row x.q := by
  intro i h p
  have a := (d.scope _).mp h
  have b := (d.inside d.good.hub).2
  have v := (d.inside h).2
  rw [b,v]
  cases d with
  | @openAt x j a₀ b₀ l z w =>
    have s := g.bound w (mt (Focus.big_write ..).mpr u)
    change y.m i = j at a
    exact s _ a (by simpa only [write,Unroll.emit,if_pos a] using p)

theorem Proper.thin (g : Proper t.threshold (z.stage k)) :
    Forced.Thin z :=
  fun α u => (g.back (z:=z) α.isLt).short (z.step α) u

theorem Normal.thin (g : Normal t.threshold Y All u)
    (p : z.stage k = beginFrom u Y) : Forced.Thin z :=
  Proper.thin (by rw [p]; exact g.initial)

end
end FastLDMI.Tier
