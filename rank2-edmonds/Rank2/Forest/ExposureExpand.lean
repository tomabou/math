import Rank2.Forest.ExposureBreach

/-! Adding a nonneighbor, and the local six-position move
following a successful two-trail descent. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n b c f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

variable {G : Roads m} {q : Game m} {P Q : Claim m}


def Basin.Next (B : Basin x y r) (q : Game m) (i b : ℕ) :=
  ∀ D : Basin x y r, B.X.ncard < D.X.ncard → q i b D.top

namespace Rules
variable (h : Rules G q)
include h

theorem expand (B : Basin x y r) (hu : u ∈ B.X) (ht : t ∉ B.X)
    (hb : LeadsTo P B.top) (he : LeadsTo P (edge u t)) (hn : LeadsTo P (neg (edge y t)))
    (hk : B.Next q i b) :
    q i (1+b) P := by
  apply h.check (Trio u y t)
  by_cases e : y = t
  · subst t
    exact h.impossible u (fun hh =>
      Good.absent hh.2 (x := 1) (u := 0) ((hb hh.1).large _ hu)
        (Good.reverse hh.2 (i := 0) (j := 1) (he hh.1)))
  by_cases e' : r = t
  · subst t
    exact h.impossible u (fun hh => hn hh.1 (hb hh.1).pivot.right)
  obtain ⟨D,hj⟩ := B.tree.next hu t
  refine h.infer ?_ (hk (B.extend e e' D) ?_)
  · exact fun hh => Basin.Holds.extend (hb hh.1) e e' D hu hj (he hh.1) (hn hh.1) hh.2
  change B.X.ncard < (insert t B.X).ncard
  rw [Set.ncard_insert_of_notMem ht]
  omega

theorem contact (B : Basin x y r) (hu : u ∈ B.X) (ht : t ∉ B.X)
    (hk : B.Next q i b) :
    q i (1+(m+(1+b))) (add B.top (gain x r u t)) := by
  apply h.testEdge y t
  · exact h.breach B hu ht (fun e => e.1.1) (fun e => e.1.2) (fun e => e.2)
  apply h.pay (b := 1+(1+b)) (by have := x.isLt; omega)
  apply h.testEdge u t
  · exact h.expand B hu ht (fun e => e.1.1.1) (fun e => e.2) (fun e => e.1.2) hk
  exact h.expand B B.first ht (fun e => e.1.1.1)
    (fun e => (Or.resolve_left e.1.1.2.1 e.2).2) (fun e => e.1.2) hk

theorem touch (B : Basin x y r) (hu : u ∈ B.X) (ht : t ∉ B.X)
    (k l : Fin m) (hi : i < 2*m) (hk : B.Next q (i+1) b) :
    q i (m+(1+(m+(1+b)))) (add B.top (corner x r u t k l)) := by
  refine h.move (StepTwo x r u t k l) B.save hi B.size ?_ (h.contact B hu ht hk)
  exact fun e hs hh => ⟨Basin.Holds.keep e.1 hs,hh.six e.1.pivot.left e.2⟩

end Rules
end Rank2.Expose.Play

