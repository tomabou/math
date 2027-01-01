import FastLDMI.Tier.Absorb

/-!
# Repacking simultaneous updates into shared arrays

Only the entries internal to a virtual leaf are read from its record.
The representation can therefore share a single pair of dense arrays
over all disjoint leaves.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor
noncomputable section
variable {V U W I K : Type} [Field K] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  {C D : V → Prop} {e : U → V}
  {g : V → I} {L B : Matrix V V K} {A M : Polar.Change V K}

variable {P : Book V K} {x : Bed V K} {h i j : V}
  {k : U} {q r : V → ℤ} {f : V → K} {l : ℤ}
  {J : Finset U}

variable {p : V → ℤ} {v : V → K} {δ : ℤ} {N : Polar.Change V K} {t : Twig V K}

variable {P₀ : Book V K} {d : Disk V K} {Y : Bin V K} {j₀ : U}

variable {u : Store V K} {c : V → Twig V K}


open Polar.Frontier
variable {D₀ : Disk V K} {a b : U} {Z : Bin V K} {P₁ : Book V K}


structure SameDisk (C : V → Prop) (d w : Disk V K) : Prop where
  initial : w.initial = d.initial
  first : w.first = d.first
  length : w.length = d.length
  row : w.row = d.row
  low : w.low = d.low
  base : ∀ i, C i → w.base i = d.base i
  linear : ∀ i j, C i → C j → w.linear i j = d.linear i j
  skew : ∀ i j, C i → C j → w.skew i j = d.skew i j
  history : ∀ i, C i → (i ∈ w.history ↔ i ∈ d.history)

omit [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Field K] in
theorem SameDisk.pack (p : SameDisk C d D₀) (s : Span C e) (a b : U) :
    D₀.pack e a b = d.pack e a b := by
  have v : D₀.linear.submatrix e e = d.linear.submatrix e e :=
    Matrix.ext fun i j => p.linear _ _ (s.mem i) (s.mem j)
  have z : D₀.skew.submatrix e e = d.skew.submatrix e e :=
    Matrix.ext fun i j => p.skew _ _ (s.mem i) (s.mem j)
  rw [Disk.pack,Disk.pack,v,z]

omit [Fintype V] in
theorem Installed.repack (w : Installed P P₀ C h d A M) (p : SameDisk C d D₀) :
    Installed P P₀ C h D₀ A M := by
  refine ⟨p.initial.symm ▸ w.start,w.mate,w.payment,w.hidden,?_,?_,?_⟩
  · intro i m n j r
    rw [p.linear i j m r]
    exact w.sparse i m (mt (p.history i m).mpr n) _ r
  · intro U _ _ e s j k v a
    rw [p.pack s,p.low]
    exact w.valid s j k (v.trans p.initial) a
  intro U _ _ e s j k v a
  have f : P.tile e D₀.base M = P.tile e d.base M := by
    rw [Book.tile,Book.tile,show D₀.base ∘ e = d.base ∘ e from funext fun i => p.base _ (s.mem i)]
  rw [f,p.pack s,p.low]
  exact Holds.effect w s j k (v.trans p.initial) a

omit [Fintype V] in
theorem File.repack (w : File P P₀ Y C h q M l d A N) (p : SameDisk C d D₀) :
    File P P₀ Y C h q M l D₀ A N := by
  refine ⟨?_,?_,w.linked.repack p,w.center,w.positive,?_⟩
  · rw [p.initial,p.first,p.length,p.row,p.low]; exact w.old
  · rw [p.low]; exact w.children
  intro i v
  rw [p.base i v]
  exact w.price i v

omit [Fintype V] in
theorem File.rebook (w : File P P₀ Y C h q M l d A N)
    (m : ∀ i, C i → P₁.mate i = P.mate i)
    (a : ∀ i, C i → P₁.pay i = P.pay i)
    (r : ∀ i, C i → P₁.offset i = P.offset i)
    (g : ∀ i, C i → ¬P₁.visible i) :
    File P₁ P₀ Y C h q M l d A N := by
  refine ⟨w.old,w.children,⟨w.linked.start,
    fun i p => (m _ p).trans (w.linked.mate i p),
    fun i p => (a _ p).trans (w.linked.payment i p),g,w.linked.sparse,w.linked.valid,?_⟩,
    w.center,w.positive,w.price⟩
  intro U _ _ e s i k p t
  rw [← Holds.effect w.linked s i k p t]
  have y : P₁.pay ∘ e = P.pay ∘ e := funext fun i => a _ (s.mem i)
  simp only [Book.tile,y,paired_eq s m,fun i => r _ (s.mem i)]

end
end FastLDMI.Tier
