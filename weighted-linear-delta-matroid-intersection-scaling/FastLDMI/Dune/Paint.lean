import FastLDMI.Coast.Ready
import FastLDMI.Arms.TJ.Tree.Done

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Dune
open Arms Polar Port Gale Coast Arms.TJ
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u d H δ : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {k₀ n n' n₁ n₂ : ℕ} {v : Axis V}
open Coordinates Dag Scalar


def Tinted (B : Matrix V V K) (P : List (Site V K)) :=
  ∀ X ∈ P, ∀ Q, Colors B univ Q → Mono X.zone Q X.normal

theorem tint (a : Open h B s P) : Tinted B P := by
  intro X g Q z i y m j w n
  obtain ⟨L,R,k⟩ := List.append_of_mem g
  obtain ⟨_,_,c,k,w',r⟩ := a _ _ _ k
  have x := z i (mem_univ i) k (mem_univ k)
    (by rw [c.entries _ y _ w'];exact mul_ne_zero m r)
  have y := z j (mem_univ j) k (mem_univ k)
    (by rw [c.entries _ w _ w'];exact mul_ne_zero n r)
  omega

theorem first (z : Center h B A p X L t) (w : Gale.Paired h A.zone) :
    Tinted B L := by
  apply tint
  apply Coast.first z.trek w
  intro Y n
  obtain ⟨v,_,d⟩ := z.march.member n
  have e : p ≠ Y.pivot := fun o => disjoint_left.mp d v.mem
    (mem_union_right _ (o ▸ z.mem))
  simp [e]

theorem second (z : Center h B A p X L t)
    (m : Mirror h q (A.zone \ X.zone)) (y : Visible q B t (B p) P u) :
    Tinted B P :=
  tint (Coast.next (Coast.visible y (z.side m) z.trek.calm.fix)
    (z.side m).paired z.cut ⟨_,z.mem,by simp⟩)

theorem last (w : ∀ X ∈ P, Seed.Child q B s δ m X) : Tinted B P :=
  fun _ k _ e => (w _ k).normal _ (fun i _ j _ => e i (mem_univ _) j (mem_univ _))

theorem Tinted.join (x : Tinted B P) (y : Tinted B R) : Tinted B (P ++ R) :=
  fun _ v => (List.mem_append.mp v).elim (x _) (y _)


end
end FastLDMI.Dune
