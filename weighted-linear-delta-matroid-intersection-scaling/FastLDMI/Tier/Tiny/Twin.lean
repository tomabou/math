import FastLDMI.Tier.Tiny.Contact

/-! # Replacing arrays outside a closed component leaves its certificate intact -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {v : Twig V K} {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


open Trial

structure Twin (c : V → Prop) (x y : Store V K) : Prop where
  m : ∀ i, c i → y.m i = x.m i
  q : ∀ i, c i → y.q i = x.q i
  data : ∀ i, c i → y.nodes i = x.nodes i
  contact : EqualOn c y.B x.B

namespace Twin
variable (w : Twin c x y)
include w

theorem region_eq (h : V) : region c y.m h = region c x.m h := by
  ext i
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by rwa [w.m i a] at *⟩

theorem stored (z : Cache P Y c x L) (v : EqualOn (c ∘ slot) M L)
    (i : V) (p : c i) :
    Stored P Y (region c y.m (y.m i)) (y.m i) y.q M (y.nodes (y.m i)) := by
  rw [w.m _ p,w.region_eq,w.data _ (z.internal p)]
  exact (z.stored i p).congr rfl ⟨fun _ t => w.q _ t.1,fun _ _ t u => v _ _ t.1 u.1⟩

theorem cache (z : Cache P Y c x L) (v : EqualOn (c ∘ slot) M L) :
    Cache P Y c y M := by
  refine ⟨⟨?_,fun _ t => (w.stored z v _ t).face,?_,?_,?_,?_,?_⟩,w.stored z v⟩
  · intro i t; rw [w.m _ t,w.m _ (z.internal t),z.fixed _ t]
  · intro i j t u f
    rw [w.m _ t,w.m _ u]
    rw [v _ _ t u] at f
    exact z.block _ _ t u f
  · intro i j t u f
    rw [w.q _ t,w.q _ u]
    rw [w.contact _ _ t u] at f
    exact z.price _ _ t u f
  · intro i j t u
    rw [w.contact _ _ t u,w.contact _ _ u t,z.skew _ _ t u]
  · intro i t; rw [w.contact _ _ t t,z.diag _ t]
  intro i j t u f
  rw [w.m _ t,w.m _ u]
  rw [w.contact _ _ t u] at f
  exact z.border _ _ t u f

theorem normal (z : Cache P Y c x L) (v : Normal m Y c x) : Normal m Y c y := by
  intro i p
  rw [w.m _ p,w.region_eq,w.data _ (z.internal p)]
  exact v i p

theorem clear {s : ℤ} (z : Cache P Y c x L) (v : Clear Y c x s) : Clear Y c y s := by
  intro i p
  rw [w.m _ p,w.region_eq,w.data _ (z.internal p)]
  exact v i p

end Twin

theorem eq_sub (s : Span c e) (h : EqualOn c A B) : A.submatrix e e = B.submatrix e e :=
  Matrix.ext fun i j => h _ _ (s.mem i) (s.mem j)

theorem eq_block (s : Span c e) (h : EqualOn (c ∘ slot) M L) : block e M = block e L :=
  eq_sub (both_span s) h

end
end FastLDMI.Tier.Tiny
