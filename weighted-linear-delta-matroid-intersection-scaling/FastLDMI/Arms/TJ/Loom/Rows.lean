import FastLDMI.Arms.TJ.Loom.Read

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

theorem sparse_row (q : Sparse h B s D m) (l : Alt B) (e : t ⊆ s) (u : i ∈ s) (b : i ∉ t) :
    blank (erased D m t) (B i) := by
  intro j z
  obtain ⟨n,x,y⟩ := mem_filter.mp z
  rw [l.skew,neg_eq_zero]
  by_contra g
  exact b ((q.row j (e n) x i u g).symm ▸ y)

theorem early_row (q : Sparse h B s D m) (l : Alt B)
    (a : March h B s (sites (P++X::L)) ∅) (b : Y ∈ P) :
    blank (erased D m X.site.zone) (B Y.site.pivot) := by
  rw [sites,List.map_append,List.map_cons] at a
  obtain ⟨t,z,w⟩ := a.split
  obtain ⟨k,g,u⟩ := z.member (X:=Y.site) (List.mem_map_of_mem b)
  have m := (w.member (.head _)).2.1
  exact sparse_row q l (subset_trans m z.sub) (g k.mem)
    (fun e => disjoint_left.mp u k.mem (m e))

namespace Links

theorem grid (z : Links h B s D m c v tgt 0 N P)
    (e : March h B s (sites P) ∅) (q : Sparse h B s D m) (l : Alt B)
    (w : blank (erased D m s) A.normal) :
    Grid B A.normal v P (setup n B A (flat N)).result.1 := by
  have t := z.table A.pivot
  refine ⟨⟨?_,?_,?_⟩,z.aligned,z.all⟩
  · rintro P X L rfl i b
    change (fill n (flat N) A.normal).result i = _
    rw [z.fill_row e w];rfl
  · rintro P X L rfl i b Y y j u
    change (if (cells n A.pivot (flat N) j).base < j.val ∧
        j.val < (cells n A.pivot (flat N) i).base then
      (fill n (flat N) (B (cells n A.pivot (flat N) j).pivot)).result i else 0) = _
    rw [if_pos (t.early z.aligned b y u),t.atCell Y (List.mem_append_left _ y) _ (Band.mem u)]
    exact z.fill_at (X:=X) (by simp) b (early_row q l e y)
  rintro P X L rfl i b j u
  apply t.previous z.aligned z.all b
  exact by_contra fun a => u (if_neg a)

theorem plan (z : Links h B A.zone D m c v tgt 0 N P)
    (x : Input h B A D m) (k : 2 < A.zone.card) (q : Slice h B A.zone (sites P)) :
    Plan h B A v tgt P (setup n B A (flat N)).result.1 (setup n B A (flat N)).result.2 :=
  ⟨k,x.active,q,z.ready,z.grid q.march x.sparse x.clean.alt x.zero,(z.table A.pivot).schedule z.all⟩

end Links

end Loom

end
end FastLDMI.Arms.TJ
