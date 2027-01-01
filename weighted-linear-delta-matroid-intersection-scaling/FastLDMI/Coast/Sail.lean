import FastLDMI.Coast.Center

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}


open Coordinates Star

theorem total (l : Journey h B s P t) :
    (P.map (fun X => X.zone.card)).sum + t.card = s.card ∧
    P.length ≤ (P.map (fun X => X.zone.card)).sum := by
  induction l with
  | nil => simp
  | @cons s X t L u x e c n ih =>
    rw [e,card_union_of_disjoint c.disjoint,List.map_cons,List.sum_cons,List.length_cons]
    have := card_pos.mpr (show X.zone.Nonempty from ⟨_,x.mem⟩)
    omega

theorem visible (e : Visible q B t f P u) (w : Mirror h q t) (b : ∀ i, h (h i) = h i) :
    Trek h B t f P u := by
  obtain ⟨_,_,_,d,x⟩ := e.chart
  exact (Coast.map d x w b).trek

namespace Center
variable (z : Center h B A p X L t)
include z

theorem side (m : Mirror h q (A.zone \ X.zone)) : Mirror h q t :=
  m.sub fun _ n => mem_sdiff.mpr
    ⟨z.trek.march.sub n,disjoint_left.mp z.cut.disjoint n⟩

theorem second (a : Bright h B A) (w : Gale.Paired h A.zone)
    (m : Mirror h q (A.zone \ X.zone)) (y : Visible q B t (B p) P u) :
    Route h q B A (L ++ P) (u ∪ X.zone) ∧ Cross B u X.zone 0 0 := by
  have c := z.trek.calm
  have v := visible y (z.side m) c.fix
  have e : Lane h q B (t ∪ X.zone) P (u ∪ X.zone) :=
    ⟨move v.march z.cut v.fixed,(z.side m).sub (by
      intro i n
      obtain ⟨r,b⟩ := mem_sdiff.mp n
      exact (mem_union.mp r).resolve_right fun j => b (mem_union_right _ j))⟩
  have o := Coast.next v (z.side m).paired z.cut ⟨_,z.mem,by simp⟩
  refine ⟨(z.beginRoute a w m).extend e o c a,
    z.cut.disjoint.mono_left v.march.sub,?_⟩
  intro i n j k
  simp [z.cut.entries _ (v.march.sub n) _ k,v.dark i n]

theorem sail (a : Bright h B A) (w : Gale.Paired h A.zone)
    (m : Mirror h q (A.zone \ X.zone)) (y : Visible q B t (B p) P u)
    (l : Slice q B u R) :
    Route h q B A (L ++ P ++ R) X.zone := by
  obtain ⟨r,k⟩ := z.second a w m y
  exact r.done l ((z.side m).sub y.flow.march.sub) k z.trek.calm a

end Center


end
end FastLDMI.Coast
