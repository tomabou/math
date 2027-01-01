import FastLDMI.Tier.Tiny.Union

/-! # Global certificate from the old root blocks -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}

variable {δ : ℤ} {w w' : Work V K} {R : Matrix V V K} {l : List V}
    {E : Matrix (V ⊕ V) V K} {g : V → V} {S : Finset V}

variable {alg : FastLDMI.Small.Patch V (V ⊕ V) K} {t : ℕ}


theorem grouped_eq (p : Grouped g M) (q : Grouped g L)
    (t : ∀ h, let e := (Subtype.val : Subtype (partOf g h) → V)
      block e M = block e L) : M = L := by
  ext i j
  by_cases d : g (slot i) = g (slot j)
  · have w := both_span (Span.subtype (partOf g (g (slot i))))
    obtain ⟨a,r⟩ := w.fill i (member g _)
    obtain ⟨b,u⟩ := w.fill j (belongs.mpr d.symm)
    have k : M _ _ = L _ _ := congrFun (congrFun (t (g (slot i))) a) b
    rw [r,u] at k
    exact k
  have a : M i j = 0 := by_contra fun n => d (p n)
  have b : L i j = 0 := by_contra fun n => d (q n)
  exact a.trans b.symm

structure Repair (m : ℕ) (δ : ℤ) (Q : Book V K) (Y : Bin V K) (x y : Store V K)
    (L M : Polar.Change V K) (A : Matrix V V K) : Prop where
  cache : Cache Q Y All y M
  normal : Normal m Y All y
  clear : Clear Y All y δ
  roots : ∀ i, x.m (y.m i) = x.m i
  internal : Aligned x.m y.B
  unit : IsUnit A.det
  aligned : Aligned x.m A
  above : Respects x.q y.q A⁻¹
  single : ∀ i, Q.mate i = i → y.q i = x.q i
  law : slide y.B * M = Polar.basis A * L

theorem Running.finish (s : Running m δ Q Y x L J X B univ w M A)
    (f : Cache P Y All x L) :
    Repair m δ Q Y x w.output L M A := by
  have a (h : V) := s.current h (.inl (mem_univ h))
  have z : Sections m δ Q Y x.m w.output M :=
    ⟨s.coordinates,s.internal,fun h => (a h).cache,fun h => (a h).normal,fun h => (a h).clear⟩
  refine ⟨z.joined,z.all_normal,z.all_clear,z.center,s.internal,s.unit,s.basis,
    ?_,fun i => (a _).single _ (member _ i),?_⟩
  · intro i j n
    exact (a _).price _ _ (member _ i) (belongs.mpr (s.basis.inverse n).symm) n
  have k : Grouped x.m L := fun i j => f.block _ _ trivial trivial
  refine grouped_eq (s.internal.slide.mul s.coordinates) (s.basis.basis.mul k) ?_
  intro h
  exact law s.unit (s.basis.split (partOf_closed _ h))
    (s.internal.split (partOf_closed _ h)) (a h).map

def Result (m : ℕ) (δ : ℤ) (Q : Book V K) (Y : Bin V K) (x : Store V K)
    (L : Polar.Change V K) (X B : Matrix V V K) (w : Work V K) :=
  ∃ M A, Repair m δ Q Y x w.output L M A ∧ w.links = Table.inBasis A X ∧ w.extra = B*A⁻¹

theorem Valid.execute {r : Axis V} {u : Axis (V ⊕ V)}
    (v : Valid alg t n m r u δ P Q Y x L D J X) (B : Matrix V V K) :
    (sweep alg r u x D J P.mate P.pay Q.pay X B).Ensures
      (Result m δ Q Y x L X B) (cap t n m D.card) := by
  refine (v.sweep_ok B).post ?_
  rintro w ⟨M,A,u⟩
  exact ⟨_,_,u.finish v.start.cache,u.links,u.extra⟩

end
end FastLDMI.Tier.Tiny
