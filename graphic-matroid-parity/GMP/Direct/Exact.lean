import GMP.Direct.Finder

/-! # Correctness and potential of a single inquiry -/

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

theorem inspection {j : ℕ}
    (found : Found (Hit B u r y sel ban) j)
    (info : ∀ i, Hit B u r y sel ban i → Reads report z (keys (B.view true).virtual r y,i.val)
      ((lookup (B.view true).virtual u r y).report i) cost) :
    let q := inspect report (keys (B.view true).virtual r y,z,j)
    q.1.1 = z ∧ (lookup (B.view true).virtual u r y).Answers (B.purpose r y sel) ban q.1.2 ∧
      q.2 ≤ cost + 4 := by
  rcases found with ⟨rfl,none⟩|⟨i,hit,rfl⟩
  · simp only [inspect,branch,Cost.eq,decide_true,ite_true,ret]
    exact ⟨True.intro,.inl ⟨rfl,fun i yes => none i (accepts.mp yes)⟩,by omega⟩
  obtain ⟨same,fee⟩ := info i hit
  simp only [inspect,branch,Cost.eq,decide_eq_true_eq,Nat.succ_ne_zero,ite_false,Cost.bind,
    Cost.sub,Nat.add_sub_cancel,same]
  exact ⟨True.intro,.inr ⟨i,accepts.mpr hit,rfl⟩,by omega⟩

def Answered (B : h.Bag) (C : Colors.Catalog D.directory (numRows n m))
    (u : Front (Row n m)) (r y : Row n m) (sel : ℕ) (ban : Classes.Ban) (z : V) :=
  let v := D.directory.seek.run (z,B.inquiry true r y sel ban)
  C.valid u v.1.1 ∧
    (lookup (B.view true).virtual u r y).Answers (B.purpose r y sel) ban v.1.2 ∧
    v.2 + C.credit u v.1.1 ≤ C.credit u z + C.price

theorem answered (used : D.directory.seek = seek find report)
    (matchRow :
      let v := find.run (z,B.inquiry true r y sel ban)
      C.valid u v.1.1 ∧ Found (Hit B u r y sel ban) v.1.2 ∧
        v.2 + C.credit u v.1.1 ≤ C.credit u z + p)
    (row : ∀ z, C.valid u z → ∀ i, Hit B u r y sel ban i →
      Reads report z (keys (B.view true).virtual r y,i.val)
        ((lookup (B.view true).virtual u r y).report i) cost)
    (enough : p + cost + 5 ≤ C.price) : Answered B C u r y sel ban z := by
  obtain ⟨ok,found,paid⟩ := matchRow
  obtain ⟨fixed,correct,bill⟩ := inspection found (row _ ok)
  simp only [Answered,used,seek,Cost.bind,frame]
  change C.valid u (inspect report (keys (B.view true).virtual r y,_)).1.1 ∧ _
  rw [fixed]
  refine ⟨ok,correct,?_⟩
  change _ + (inspect report (keys (B.view true).virtual r y,_)).2 + 1 +
    C.credit u (inspect report (keys (B.view true).virtual r y,_)).1.1 ≤ _
  rw [fixed]
  simp only [Prod.mk.eta] at bill
  omega

structure Exact (B : h.Bag) (D : Dispatch.Service V)
    (C : Colors.Catalog D.directory (numRows n m)) : Prop where
  levels : C.level = h.rank
  base : ∀ u z, C.valid u z → (B.view true).initial.Refines u
  query : ∀ u r y sel ban, Admissible B u r y sel ban → ∀ z, C.valid u z →
    Answered B C u r y sel ban z
  route : ∀ u z, C.valid u z → ∀ r y, B.sense true r → B.sense true y →
    h.rank r = h.rank y → 0 < h.rank r →
      Reads D.classify z (keys (B.view true).virtual r y) (B.verdict r y) C.price

end GMP.Direct
