import Rank2.Internal.AuditGraft
import Rank2.Internal.AuditFlight

/-! The second phase of the comparison proof, carrying a concrete
rooted tree and a concrete directed forest. The arithmetic moves are
those of ExposureExpand. Inserting a child now has its own charge. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Play
open Internal Internal.Cut Expose Expose.Play Expose.Device
open Internal.Bridge (frames)
open Rank2.Prime (Edge)
open scoped Classical

variable {m d n b i : ℕ} {x y r t u : Fin m} {G : Roads m}
    {f : Gear d m (frames m)} {P : Claim m}

structure BasinInfo (B : Basin x y r) where
  tree : Recorded B.tree x
  net : Directed B.net

def After (B : Basin x y r) (f : Gear d m (frames m)) (G : Roads m) (i b : ℕ) :=
  ∀ D : Basin x y r, BasinInfo D → B.X.ncard < D.X.ncard → game f G i b D.top

variable {B : Basin x y r}

theorem expand (a : BasinInfo B) (hu : u ∈ B.X) (ht : t ∉ B.X)
    (hb : LeadsTo P B.top) (he : LeadsTo P (edge u t)) (hn : LeadsTo P (neg (edge y t)))
    (hk : After B f G i b) : game f G i (1+(m+b)) P := by
  have h := rules f G
  apply h.check (Trio u y t)
  by_cases e : y = t
  · subst t
    exact h.impossible u (fun hh =>
      Good.absent hh.2 (x := 1) (u := 0) ((hb hh.1).large _ hu)
        (Good.reverse hh.2 (i := 0) (j := 1) (he hh.1)))
  by_cases e' : r = t
  · subst t
    exact h.impossible u (fun hh => hn hh.1 (hb hh.1).pivot.right)
  apply graft a.tree hu ht
  intro D s hj
  refine h.infer ?_ (hk (B.extend e e' D) ⟨s,a.net⟩ ?_)
  · exact fun hh => Basin.Holds.extend (hb hh.1) e e' D hu hj (he hh.1) (hn hh.1) hh.2
  change B.X.ncard < (insert t B.X).ncard
  rw [Set.ncard_insert_of_notMem ht]
  omega

theorem contact (a : BasinInfo B) (hu : u ∈ B.X) (ht : t ∉ B.X)
    (hk : After B f G i b) :
    game f G i (1+(1+(1+(m+b)))) (add B.top (gain x r u t)) := by
  have h := rules f G
  apply h.testEdge y t
  · exact h.pay (b := m+(1+b)) (by omega)
      (h.breach B hu ht (fun e => e.1.1) (fun e => e.1.2) (fun e => e.2))
  apply h.testEdge u t
  · exact expand a hu ht (fun e => e.1.1.1) (fun e => e.2) (fun e => e.1.2) hk
  exact expand a B.first ht (fun e => e.1.1.1)
    (fun e => (Or.resolve_left e.1.1.2.1 e.2).2) (fun e => e.1.2) hk

theorem touch {o : Fin m} (s : Recorded G o) (a : BasinInfo B) (hu : u ∈ B.X) (ht : t ∉ B.X)
    (k l : Fin m) (hi : i < 2*m) (hk : After B f G (i+1) b) :
    game f G i (m+(1+(1+(1+(m+b))))) (add B.top (corner x r u t k l)) := by
  refine (Lanes.basin s B a.tree a.net).move (StepTwo x r u t k l) hi ?_ (contact a hu ht hk)
  exact fun e hs hh => ⟨Basin.Holds.keep e.1 hs,hh.six e.1.pivot.left e.2⟩

end Rank2.Audit.Play
