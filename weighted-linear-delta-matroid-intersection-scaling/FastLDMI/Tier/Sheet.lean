import FastLDMI.Tier.Book

/-!
# A forest layer with arbitrary internal coordinate maps

All equality queries can be read from this layer. The sealed part of
a cluster is allowed to have an aperture different from a physical
graph. No global regular selection is needed to define a layer.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V} {a : W → U}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

structure Cluster (P : Book V K) (C : V → Prop) (h : V) (q : V → ℤ)
    (M : Polar.Change V K) : Prop where
  center : C h
  mate : ∀ i, C i → C (P.mate i)
  isolated : ∀ i, C i → P.mate i = i → ∀ j, C j → i = j
  parity : ∀ i, C i → q h % 2 = q i % 2
  point : P.mate h = h →
    ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
      Span C e → ∀ s, (P.tile e s M).SameLaw (Table.terminal K (s ∘ e))
  good : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → ∀ k, e k = h → (P.tile e q M).Good k
  covered : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span C e → ∀ k, e k = h → Covers (P.tile e q M) (P.quiet e) k (emptyPlane U K)

structure Sheet (P : Book V K) (C : V → Prop) (x : Bed V K) (M : Polar.Change V K) :
    Prop where
  fixed : ∀ i, C i → x.m (x.m i) = x.m i
  faces : ∀ i, C i → Cluster P (region C x.m (x.m i)) (x.m i) x.q M
  block : ∀ i j, C (slot i) → C (slot j) → M i j ≠ 0 → x.m (slot i) = x.m (slot j)
  price : ∀ i j, C i → C j → x.B i j ≠ 0 → -x.q i ≤ x.q j
  skew : ∀ i j, C i → C j → x.B i j = -x.B j i
  diag : ∀ i, C i → x.B i i = 0
  border : ∀ i j, C i → C j → x.B i j ≠ 0 → x.m i ≠ x.m j

namespace Sheet
omit [Fintype V]
variable (z : Sheet P C x M)
include z
section
omit [DecidableEq V]

theorem internal (p : C i) : C (x.m i) := (z.faces i p).center.1
theorem same (p : C i) : x.m (P.mate i) = x.m i := ((z.faces i p).mate i ⟨p,rfl⟩).2
theorem mate (p : C i) : C (P.mate i) := ((z.faces i p).mate i ⟨p,rfl⟩).1
theorem parity (p : C i) : x.q (x.m i) % 2 = x.q i % 2 := (z.faces i p).parity i ⟨p,rfl⟩

theorem isolated (p : C i) (t : P.mate i = i) (v : C j) (m : x.m j = x.m i) : j = i :=
  ((z.faces i p).isolated i ⟨p,rfl⟩ t _ ⟨v,m⟩).symm

end

omit [DecidableEq V] in
theorem single (p : C i) (t : P.mate i = i) : x.m i = i :=
  z.isolated p t (z.internal p) (z.fixed _ p)

variable (s : Span C e)
include s

section
omit [DecidableEq V] [Fintype U] [DecidableEq U]

theorem alt : Alt (x.B.submatrix e e) :=
  ⟨fun i => z.diag _ (s.mem i),fun i j => z.skew _ _ (s.mem i) (s.mem j)⟩

theorem allowed : Respects (-(x.q ∘ e)) (x.q ∘ e) (x.B.submatrix e e) :=
  fun {i j} n => z.price _ _ (s.mem i) (s.mem j) n

end

section
omit [DecidableEq U]

theorem localMap : Local (name (x.m ∘ e)) (Tier.block e M) := by
  intro i j n
  apply name_eq.mpr
  have k := z.block _ _ ((both_span s).mem i) ((both_span s).mem j) n
  simpa only [Function.comp_apply,spot] using k

theorem mates (i j : U) (v : e j = P.mate (e i)) : name (x.m ∘ e) i = name (x.m ∘ e) j :=
  name_eq.mpr (by simp only [Function.comp_apply,v,z.same (s.mem i)])

theorem named (j : Names (x.m ∘ e)) : Cluster P (region C x.m j.val) j.val x.q M := by
  obtain ⟨i,_,v⟩ := mem_image.mp j.property
  rw [← v]; exact z.faces _ (s.mem i)

omit z [Field K] in
theorem child (j : Names (x.m ∘ e)) :
    Span (region C x.m j.val) (fun i : Polar.Part (name (x.m ∘ e)) j => e i.val) := by
  refine ⟨s.inj.comp Subtype.val_injective,fun i => ⟨s.mem _,congrArg Subtype.val i.property⟩,?_⟩
  rintro k ⟨p,v⟩
  obtain ⟨i,rfl⟩ := s.fill _ p
  exact ⟨⟨i,Subtype.ext v⟩,rfl⟩

end

omit [DecidableEq U] in
theorem heads :
    ∃ b : Heads (name (x.m ∘ e)), ∀ j, e (b j).val = j.val := by
  choose u v using fun j => (child s j).fill _ (z.named s j).center
  exact ⟨u,v⟩

theorem merge (q : V → ℤ) :
    Table.join (name (x.m ∘ e)) (P.parts e q M (name (x.m ∘ e))) = P.tile e q M :=
  P.join_tile _ _ _ _ (z.mates s) (z.localMap s)

variable {b : Heads (name (x.m ∘ e))} (w : ∀ j, e (b j).val = j.val)
include w

theorem children (j : Names (x.m ∘ e)) :
    (P.parts e x.q M (name (x.m ∘ e)) j).Good (b j) :=
  (z.named s j).good (child s j) _ (w j)

theorem masks (j : Names (x.m ∘ e)) :
    Covers (P.parts e x.q M (name (x.m ∘ e)) j)
      (P.quiet (fun i : Polar.Part (name (x.m ∘ e)) j => e i.val))
      (b j) (emptyPlane _ _) :=
  (z.named s j).covered (child s j) _ (w j)

end Sheet

end
end FastLDMI.Tier
