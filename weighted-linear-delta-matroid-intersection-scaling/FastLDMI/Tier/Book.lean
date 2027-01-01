import FastLDMI.Tier.Block

/-!
# Real charges and pending offsets

The signed pair charge uses the saved membership. The correction for
each deferred record is distributed over its physical axes. Only the
sum in a complete component is used. The visible pairs are constrained
when lifting the all-empty exposed choice.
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

structure Book (V K : Type) extends Input V K where
  offset : V → ℤ
  visible : V → Prop

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

namespace Book

variable (P : Book V K) (e : U → V) (q : V → ℤ) (A : Polar.Change V K)

def tile : Table U K where
  legal := P.paired e
  fee J := cost (P.pay ∘ e) J - ∑ i, P.offset (e i)
  q := q ∘ e
  map := block e A

def parts (g : U → I) : Table.Tables g K :=
  fun i => P.tile (fun j : Polar.Part g i => e j.val) q A

def quiet (J : Finset U) := ∀ i ∈ J, ¬P.visible (e i)

omit [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U] in
theorem quiet_empty : P.quiet e ∅ := by simp [quiet]

omit [Fintype V] [DecidableEq V] [Field K] [Fintype I] in
theorem quiet_eq (g : U → I) :
    allParts g (fun i => P.quiet (fun j : Polar.Part g i => e j.val)) = P.quiet e := by
  ext J
  constructor
  · intro h i p; exact h _ ⟨i,rfl⟩ ((mem_cut g).mpr p)
  exact fun h _ i p => h _ ((mem_cut g).mp p)

omit [Fintype V] [DecidableEq V] in
theorem fee (g : U → I) (J : Finset U) :
    (Table.join g (P.parts e q A g)).fee J = (P.tile e q A).fee J := by
  change (∑ i,
    ((P.pieces e q P.mat g i).fee (cut g i J) -
      ∑ j : Polar.Part g i, P.offset (e j.val))) = _
  rw [sum_sub_distrib]
  have y := P.join_pay e q P.mat g J
  have u := Bundle.sum g (P.offset ∘ e)
  exact congrArg₂ (· - ·) y u.symm

omit [Fintype V] [DecidableEq V] in
theorem legal (g : U → I) (t : ∀ i j, e j = P.mate (e i) → g i = g j) (J : Finset U) :
    (Table.join g (P.parts e q A g)).legal J ↔ (P.tile e q A).legal J :=
  (P.paired_cut e q P.mat g t J).symm

omit [Fintype V] [DecidableEq V] in
theorem join_tile (g : U → I) (t : ∀ i j, e j = P.mate (e i) → g i = g j)
    (u : Local g (block e A)) :
    Table.join g (P.parts e q A g) = P.tile e q A := by
  have z : (Table.join g (P.parts e q A g)).map = block e A := by
    change weave g (fun i => block (fun j : Polar.Part g i => e j.val) A) = _
    rw [← u.weave]
    simp only [block_block,Function.comp_def]
  have le := funext fun J => propext (P.legal e q A g t J)
  have fe := funext (P.fee e q A g)
  let R := Table.join g (P.parts e q A g)
  change Table.mk (Table.join g (P.parts e q A g)).legal (Table.join g (P.parts e q A g)).fee R.q
    (Table.join g (P.parts e q A g)).map = _
  rw [le,fe,z]; rfl

omit [Fintype V] [DecidableEq V] [Field K] in
theorem rise (k : U) (l : ℤ) (m : r ∘ e = grow (q ∘ e) k l) :
    (P.tile e q A).rise k l = P.tile e r A := by simp [tile,Table.rise,m]

omit [Fintype V] [DecidableEq V] [DecidableEq U] in
theorem act {L : Polar.Change U K} (m : block e M = L * block e A) :
    (P.tile e q A).act L = P.tile e q M := by simp [tile,Table.act,m]

end Book

end
end FastLDMI.Tier
