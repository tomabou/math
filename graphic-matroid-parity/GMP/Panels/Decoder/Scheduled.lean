import GMP.Panels.Decoder.Entrance

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open UMP.HI Finset
open scoped Classical

variable {n m p k i : ℕ} {G : GMP.Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {x y : Node n m}
    {Q R : UMP.Selection m} {X : Array ℕ} {Y : Array Bit}
    {L : Trail.Library} {rows : Array Tree.Row} {points : Tour.Points}
    {rot rank : ℕ → ℕ}

namespace Schedule

variable (E : Schedule p R)


noncomputable def edge (d : Fin (2*p)) : Tree.Edge m :=
  (E.id (labels p d).1,(labels p d).2)

noncomputable def node (n : ℕ) (d : Fin (2*p)) : Node n m := .inl (E.edge d)

@[simp] theorem edge_at (j : Fin p) (b : Bool) :
    E.edge (number (j,b)) = (E.id j,b) := by simp [edge]

theorem edge_inj : Function.Injective E.edge := by
  intro a b eq
  have h := congrArg Prod.snd eq
  exact (labels p).injective (Prod.ext (E.inj (congrArg Prod.fst eq)) h)

theorem node_inj (n : ℕ) : Function.Injective (E.node n) :=
  fun _ _ eq => E.edge_inj (Sum.inl.inj eq)

theorem member (h : FrozenChart G s t k a) (j : Fin (2*p)) :
    E.node n j ∈ h.original R :=
  h.original_real.mpr ((E.all _).mpr ⟨_,rfl⟩)

theorem covers (h : FrozenChart G s t k a) (x : Node n m) :
    x ∈ h.original R ↔ ∃ j, E.node n j = x := by
  constructor
  · intro hx
    obtain ⟨a,ha,b,rfl⟩ := h.original_iff.mp hx
    obtain ⟨j,rfl⟩ := (E.all _).mp ha
    exact ⟨number (j,b),by simp [node]⟩
  rintro ⟨j,rfl⟩
  exact E.member h j

theorem sum (h : FrozenChart G s t k a) (g : Node n m → Bit) :
    ∑ j, g (E.node n j) = ∑ x ∈ h.original R, g x := by
  refine sum_bij (fun j _ => E.node n j) (fun j _ => E.member h j)
    (fun _ _ _ _ e => E.node_inj n e) ?_ (fun _ _ => rfl)
  intro x hx
  exact (E.covers h x).mp hx |>.elim fun j eq => ⟨j,mem_univ _,eq⟩

include E in
theorem size : p ≤ m := by simpa using Fintype.card_le_of_injective E.id E.inj

theorem output (read : Encodes X (Fin.val ∘ E.id))
    (bits : Small.Bits (fun j => h.beta i Q (E.node n j)) Y) : Beta h i Q X Y := by
  refine ⟨by rw [bits.1,read.1],?_⟩
  intro j w get b
  let d : Fin p := ⟨j.val,by rw [← read.1]; exact j.isLt⟩
  have eq : E.id d = w := Fin.ext (Option.some.inj ((read.2 d).symm.trans get))
  have out := bits.2 (number (d,b))
  simp only [node,E.edge_at,eq] at out
  exact out

end Schedule

end GMP.Panels.Decoder
