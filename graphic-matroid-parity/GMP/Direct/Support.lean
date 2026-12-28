import GMP.Direct.Exact

/-! # The five calls and the two orientations of a private pair -/

namespace GMP.Direct

open GMP.Search GMP.Search.Ordered.Input UMP.HI
open GMP.Panels GMP.Cost GMP.Reduction.ArrayCode GMP.Outer GMP.Queries
open GMP.Shell.Meta GMP.Panels.FrozenChart

variable {n m k c d j d₀ a₀ : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {U : Plugs.Store}
  {W V X Y Z : Type} {prep : Shelf.ReadWords W} {ask : Shelf.Get W} {w : W}
  {v : Tour.History.Data} {cmd : Kernel.Params}
  {mode : Shelf.Mode} {D : Dispatch.Service V} {A : Room.Contact W V}

attribute [local irreducible] FrozenChart.pack
open GMP.Panels.Dispatch (Keys Request Reply lookup keys)
open GMP.Queries.Posts (Reads Permitted)
variable {B : h.Bag} {u : Front (Row n m)} {r y i : Row n m}
  {sel : ℕ} {ban : Classes.Ban} {z : V} {p : ℕ}
variable {C : Colors.Catalog D.directory (numRows n m)}
  {find : Finder V} {report : Reporter V} {cost : ℕ}

namespace Exact
variable (o : Exact B D C)
include o

theorem regular (low : (B.view true).initial.Refines u)
    (l : B.sense true r) (s : B.sense true y)
    (reach : (B.view true).virtual.Reach r y) (pos : 0 < h.rank r)
    (a : ¬ B.forced r y) (b : ¬ B.forced y r) :
    Dispatch.RegularAccess D (B.view true).virtual u r y C := by
  have run : ∀ z, C.valid u z → ∀ sel, sel ≤ 2 → ∀ ban,
      Answered B C u r y sel ban z := by
    intro z good sel le ban
    have msg := B.query_ordinary low l s reach.level pos (B.mated reach) a b le ban
    exact o.query _ _ _ _ _ ⟨msg,fun _ => reach⟩ z good
  refine ⟨⟨?_⟩,fun z ok j small x => (run z ok j small x).2.2⟩
  intro z ok j small x
  obtain ⟨valid,reply,_⟩ := run z ok j small x
  refine ⟨valid,?_⟩
  rcases B.request_target (sel := j) (r := r) (w := y) low with eq|⟨e,conf,eq⟩|big
  · rw [← eq] at reply
    exact .inl reply
  · rw [eq] at reply
    exact .inr ⟨e,conf,reply⟩
  omega

theorem limited (low : (B.view true).initial.Refines u)
    (l : B.sense true r) (s : B.sense true y) (same : h.rank r = h.rank y)
    (pos : 0 < h.rank r) (f : B.forced r y) :
    Dispatch.LimitedAccess D (B.view true).virtual u r y C := by
  refine ⟨f,B.one_color low (B.forced_latched f),?_,?_⟩
  · intro z ok
    have request := B.query_first low l s same pos f
    obtain ⟨valid,reply,fee⟩ := o.query _ _ _ _ _
      ⟨request,fun eq => False.elim (by change 1 = 2 at eq; omega)⟩ z ok
    exact ⟨valid,⟨_,reply,rfl,rfl,rfl⟩,fee⟩
  intro z ok i _ nz
  have request := B.query_outside low l s same pos f nz
  obtain ⟨valid,reply,fee⟩ := o.query _ _ _ _ _
    ⟨request,fun eq => False.elim (by change 0 = 2 at eq; omega)⟩ z ok
  exact ⟨valid,⟨_,reply,rfl,rfl,rfl⟩,fee⟩

theorem supports : Dispatch.Supports D (B.view true).virtual C := by
  refine ⟨o.levels,?_⟩
  intro u z ok _ r y reach req pos
  have low := o.base u z ok
  have l := B.kept_at low req.1
  have s := B.kept_at low req.2.1
  have same : h.rank r = h.rank y := reach.level
  obtain ⟨sameTag,fee⟩ := o.route u z ok r y l s same pos
  dsimp only
  rw [sameTag]
  refine ⟨ok,?_,by dsimp only; omega⟩
  by_cases a : B.forced r y
  · rw [show B.verdict r y = (true,false) by simp [Bag.verdict,Bands.classify,a]]
    exact o.limited low l s same pos a
  by_cases b : B.forced y r
  · rw [show B.verdict r y = (true,true) by simp [Bag.verdict,Bands.classify,a,b]]
    exact o.limited low s l same.symm (same ▸ pos) b
  rw [show B.verdict r y = (false,false) by simp [Bag.verdict,Bands.classify,a,b]]
  exact o.regular low l s reach pos a b

end Exact
end GMP.Direct
