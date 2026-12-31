import Rank2.OnlineExposure.Survey
import Rank2.Internal.AuditNetwork

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device Audit
open Internal.Bridge (frames)
open Audit.Play (Recorded Directed)
open Rank2.Prime (Edge)
open Rank2.Forest

variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}
variable {G : Roads m} {P Q : Claim m} {R : Request m} {hd : 6 ≤ d}
  {X Y : Set (Fin m)} {x y r t o : Fin m} {p : Grow.Parent m} {α β : MaskBits m}
  {f : Gear d m (frames m)}


namespace Program

def wholeSet (m : ℕ) : MaskBits m := fun _ => true
def point (r : Fin m) : MaskBits m := fun i => i == r
def omitPoint (r : Fin m) : MaskBits m := fun i => i != r
def pair (x y : Fin m) : MaskBits m := fun i => (i == x) || (i == y)
def minus (α β : MaskBits m) : MaskBits m := fun i => α i && !β i
def links (p : Grow.Parent m) : EdgeBits m :=
  fun i j => ((p j == i) && (p j != j)) || ((p i == j) && (p i != i))

@[simp] theorem all_set : carrier (wholeSet m) = Set.univ := by
  ext i;simp [carrier,wholeSet]
@[simp] theorem point_set : carrier (point r) = {r} := by
  ext i;simp [carrier,point]
@[simp] theorem omit_set : carrier (omitPoint r) = {r}ᶜ := by
  ext i;simp [carrier,omitPoint]
@[simp] theorem pair_set : carrier (pair x y) = {x,y} := by
  ext i;simp [carrier,pair]
@[simp] theorem minus_set : carrier (minus α β) = carrier α \ carrier β := by
  ext i;simp [carrier,minus]
@[simp] theorem links_graph : relation (links p) = Graph (Grow.links p) := by
  funext i j
  apply propext
  simp [relation,links,Grow.links_iff,Grow.arc_iff]

theorem pay {s : Ticket d m (frames m) I} {S : I → Prop} {q : I → Script d m (frames m)}
    (hs : ∀ {K : Type} [Field K] [DecidableEq K] (g : Gauge K)
      (x : Desk d m (frames m) K) {W : Cells m K}, P K W → Signals g s x S (n*Dispatch.rate m) 0)
    (hp : ∀ z, S z → Wins f G i b P (q z)) :
    Wins f G i (n+b) P (s q) :=
  spend (S:=S) (by
    intro K _ _ g x W hw
    exact (hs g x hw).weaken (fun _ h => h) (Nat.mul_le_mul_left _ (Dispatch.rate_le _)) le_rfl) hp

def recenter (p : Grow.Parent m) (r : Fin m) : Ticket d m k (Grow.Parent m) :=
  Search.build r (links p) (wholeSet m) (point r)

theorem Wins.recenter (s : Recorded G x) {q : Grow.Parent m → Script d m (frames m)}
    (hk : ∀ p, Grow.Forest (Graph G.arcs) {r} Set.univ p → Wins f G i b P (q p)) :
    Wins f G i (m*m+b) P (Program.recenter s.parent r q) := by
  have hr : Reaches Set.univ {r} (Graph G.arcs) :=
    fun T ht hu he => G.linked.edge ht ⟨r,hu rfl⟩ he
  unfold Program.recenter
  refine Program.pay ?_ hk
  intro K _ _ g u W _
  exact Search.build_ok r (by rw [links_graph,←s.known]) all_set point_set hr (Set.subset_univ _)

def cross (x r : Fin m) (p : Grow.Parent m) (α : MaskBits m) : Ticket d m k (PairAt m) :=
  Search.cut x p α (minus (omitPoint r) α) false

theorem Wins.cross {N : Net x r y} (a : Directed N) (hX : carrier α = X)
    (hx : x ∈ X) (hy : y ∈ X) (hr : r ∉ X) (hne : X ≠ {r}ᶜ)
    {q : PairAt m → Script d m (frames m)}
    (hk : ∀ u ∈ X, ∀ t ∉ X, t ≠ r → (u,t) ∈ N.arcs → Wins f G i b P (q (u,t))) :
    Wins f G i (m+b) P (Program.cross x r a.parent α q) := by
  let Y := ({r}ᶜ : Set (Fin m)) \ X
  have hd : Disjoint X Y := Set.disjoint_left.mpr (fun _ t h => h.2 t)
  obtain ⟨u,hu,t,ht,htr,he⟩ := N.cross hx hy hr hne
  rw [a.known] at he
  have hs : Grow.cutEdge a.parent X Y false u t := ⟨hu,⟨htr,ht⟩,.inl he⟩
  refine Program.pay (S := fun z => Grow.cutEdge a.parent X Y false z.1 z.2) ?_ ?_
  · intro K _ _ g e W _
    exact Search.cut_ok x hX (by simp [Y,hX]) hd hs
  rintro ⟨u,t⟩ ⟨hu,ht,h⟩
  apply hk u hu t ht.2 ht.1
  rw [a.known]
  exact h.resolve_right (by simp)

def border (x : Fin m) (p : Grow.Parent m) (α β : MaskBits m) : Ticket d m k (PairAt m) :=
  Search.cut x p β (minus α β) true

theorem Wins.border {T : Span X} (a : Recorded T x) (hX : carrier α = X) (hY : carrier β = Y)
    (hs : Y ⊆ X) (hn : Y.Nonempty) (he : Y ≠ X)
    {q : PairAt m → Script d m (frames m)}
    (hk : ∀ u ∈ Y, ∀ v ∈ X \ Y, (u,v) ∈ T.arcs → Wins f G i b P (q (u,v))) :
    Wins f G i (m+b) P (Program.border x a.parent α β q) := by
  have hd : Disjoint Y (X \ Y) := Set.disjoint_left.mpr (fun _ t h => h.2 t)
  obtain ⟨u,hu,v,hv,e⟩ := T.linked.edge hs hn he
  rw [a.known] at e
  have hy : Grow.cutEdge a.parent Y (X \ Y) true u v :=
    ⟨hu,hv,((Grow.links_iff ..).mp e).imp_right (fun t => ⟨rfl,t⟩)⟩
  refine Program.pay (S := fun z => Grow.cutEdge a.parent Y (X \ Y) true z.1 z.2) ?_ ?_
  · intro K _ _ g d W _
    exact Search.cut_ok x hY (by simp [hX,hY]) hd hy
  rintro ⟨u,v⟩ ⟨hu,hv,h⟩
  apply hk u hu v hv
  rw [a.known]
  exact (Grow.links_iff ..).mpr (h.imp_right And.right)


end Program

end Rank2.OnlineExposure
