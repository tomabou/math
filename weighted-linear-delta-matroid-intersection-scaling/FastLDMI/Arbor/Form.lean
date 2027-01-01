import FastLDMI.Arbor.Names
import FastLDMI.Arbor.Two

/-!
# Forming the stored record of a new branch from a scan

Only the rank property on the internal star instance and grades of
the row need to be supplied. No selection of physical leaves is used
in constructing this record.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section
variable {V K U : Type} [Field K] [DecidableEq V] [Fintype V]
  [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V} {q : V → ℤ}
  {L M : Matrix V V K} {e : U → V} {x : Bed V K} {k : U} {f : V → K} {l : ℤ}

structure Seed (C : V → Prop) (h : V) (x : Bed V K) (f : V → K) : Prop where
  center : C h
  normalized : f h = 1
  level : ∀ i, C i → f i ≠ 0 → x.q h = x.q i
  parity : ∀ i, C i → x.q h % 2 = x.q i % 2
  spans : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    ∀ (k : U), e k = h → ∀ (m : U → U), (∀ i, e (m i) = x.m (e i)) →
      Power m (tight (x.q ∘ e) (x.B.submatrix e e)) k (f ∘ e)

namespace Seed
variable (a : Seed C h x f) (r : Surface P C x L) (b : Alt P.mat)
  (s : Span C e) (k' : e k = h)
include a

omit [Fintype V] [Fintype U] [DecidableEq U] in
theorem row (s : Span C e) (k' : e k = h) : Ready (x.q ∘ e) k (f ∘ e) :=
  ⟨by simp [k',a.normalized],fun i n => (by
    rw [Function.comp_apply,k']; exact (a.level _ (s.mem _) n).le)⟩

include r b

theorem certificate (s : Span C e) (k' : e k = h)
    {v : Heads (name (x.m ∘ e))} (t : ∀ i, e (v i).val = i.val) :
    Table.Formation (name (x.m ∘ e)) (P.pieces e x.q L (name (x.m ∘ e))) v
      (x.B.submatrix e e) k (f ∘ e) := by
  refine ⟨r.children s t,r.skew s b,r.allowed s,a.row s k',?_⟩
  rw [Input.join_price]
  have z : exactRow (x.q ∘ e) k (f ∘ e) = f ∘ e := by
    ext i
    rw [exactRow]; split
    · rfl
    rename_i n
    exact Eq.symm (by by_contra u; apply n; rw [Function.comp_apply,k']
                      exact a.level _ (s.mem _) u)
  rw [z]
  exact a.spans s _ k' _ (Surface.fullHead t)

theorem effect (s : Span C e) (k' : e k = h) (v : Retouch C h f M L) (p : 0 < l) :
    (P.tile e x.q M).Ordinary ∧ ((P.tile e x.q M).rise k l).Good k := by
  obtain ⟨b₀,t⟩ := r.heads s
  have g := a.certificate r b s k' t
  let m := name (x.m ∘ e)
  have eq : Table.node m (P.pieces e x.q L m) (x.B.submatrix e e) k (f ∘ e) =
      P.tile e x.q M := by
    rw [← P.update e x.q L (v s k k'),← r.weave s]
    simp only [m,Table.node,Table.act,fuse,Matrix.mul_assoc]
  rw [← eq]
  exact ⟨g.ordinary,g.good p⟩

theorem form (v : Retouch C h f M L) (p : 0 < l) (g : Shift C h x.q q l)
    (split : ∃ i, C i ∧ x.m i ≠ x.m h) (n : ∀ i, C i → P.mate i ≠ i) :
    Branch P C h q M l f x L := by
  refine ⟨r,p,a.center,split,n,a.parity,
    ⟨a.normalized,fun i y u => (a.level i y u).le⟩,g,v,?_,?_⟩
  · intro U _ _ e s
    obtain ⟨k,k'⟩ := s.fill _ a.center
    exact (a.effect r b s k' v p).1
  intro U _ _ e s k k'
  rw [← P.rise e x.q M k _ (g.view s k')]
  exact (a.effect r b s k' v p).2

end Seed
end
end FastLDMI.Arbor
