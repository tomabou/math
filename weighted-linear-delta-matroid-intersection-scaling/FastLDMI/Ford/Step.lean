import FastLDMI.Brook.Main

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Ford
open Arms Polar Gale Coast Shoal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t H u v a b w δ : Finset V}
    {f g x y : V → K} {A X Y : Site V K} {p i j : V} {l : List V}
    {L P R : List (Site V K)}


def Hit (h : V → V) (B : Matrix V V K) (s : Finset V) (f g : V → K) (u : Finset V) :=
  Coast.Real h s u ∧ KernelTest B u f g

def High (H : Finset V) (l : List V) (h : V → V) (B : Matrix V V K) (s : Finset V)
    (f g : V → K) (u : Finset V) :=
  Hit h B s f g u ∧ ∀ v, More H l u v → Hit h B s f g v → u = v

/-- The suffix may end at the empty set only when every later site fails. -/
def End (H : Finset V) (l : List V) (h : V → V) (B : Matrix V V K) (s : Finset V)
    (f g : V → K) (u : Finset V) :=
  (u = ∅ ∧ ¬sees h B s f g) ∨ High H l h B s f g u

theorem Hit.seen (e : Hit h B s f g u) : sees h B s f g :=
  ⟨_,e.1.sub,e.1.legal,e.2⟩

theorem Hit.lift (e : Hit h B s f g u) (p : s ⊆ t) : Hit h B t f g u :=
  ⟨⟨e.1.sub.trans p,e.1.legal,e.1.nonempty⟩,e.2⟩

structure Step (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K)
    (A : Site V K) (t : Finset V) : Prop where
  here : Bright h B A
  off : A.off f
  union : s = A.zone ∪ t
  split : Cross B A.zone t A.normal (B A.pivot)
  left : Calm h B A.zone
  right : Calm h B t

theorem step (r : Trek h B s f (A :: P) u) :
    ∃ t, Step h B s f A t ∧ Trek h B t f P u := by
  obtain ⟨t,w,e,y,c,k⟩ := r.step
  exact ⟨t,⟨w,e,y,c,r.calm.restrict (y ▸ subset_union_left) w.whole,k.calm⟩,k⟩

variable {r : Step h B s f A t}
namespace Step
include r

theorem head : A.zone ⊆ s := by rw [r.union];exact subset_union_left

theorem tail : t ⊆ s := by rw [r.union];exact subset_union_right

theorem direct (x : Coast.Real h A.zone u) :
    KernelTest B u f g ↔ f A.pivot ≠ 0 ∧ KernelTest B u A.normal g := by
  have v := r.left.broken x.sub x.legal x.nonempty
  rw [test_swap,v.signal,test_swap (f:=A.normal),v.signal]
  have y : f ⬝ᵥ echo B u g = f A.pivot * (A.normal ⬝ᵥ echo B u g) := by
    rw [← smul_eq_mul,←smul_dotProduct,dotProduct_comm,dotProduct_comm _ (echo B u g)]
    exact support_dot (v.flat _).1.1 (fun _ k => r.off _ (x.sub k))
  rw [y,mul_ne_zero_iff]

theorem both (x : Coast.Real h A.zone u) (y : Coast.Real h t v) :
    KernelTest B (u ∪ v) f g ↔ KernelTest B u A.normal g ∧ KernelTest B v f (B A.pivot) := by
  have a := r.left.broken x.sub x.legal x.nonempty
  have b := r.right.broken y.sub y.legal y.nonempty
  have j := r.off.silent (Site.Active.inside x.sub (a.flat _))
  rw [(r.split.restrict x.sub y.sub).factor a b,wedge_dot,j,zero_mul,zero_sub,
    neg_ne_zero,mul_ne_zero_iff,←a.signal,←b.signal,test_swap (s:=v),and_comm]
end Step


end
end FastLDMI.Ford
