import NR15.Root.HiSave
import NR15.Root.HiTwigs

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR53.Branched.Rescan.Period NR53.Phys.Reader NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n r p h : ℕ} {A : Mat F r p}
  {J : Selection p} {S : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {C : Matrix (Fin n) (Fin n) F} {i : Fin n}
  {z y : Depot F} {x : Tableau F} {v : Addr} {l : Ordinary.Answer}
  {d₀ : Packing.IndexStack F} {live : Mem Bool} {b : Mem ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {M : Fin n → Fin n}
  {g : ↥S → Fin n} {τ : Reprice.Task (Ordinary.Name p S) n} {q : Fin n → ℤ}
open NR53.Phys.Bands

variable [NeZero n] {e : ℕ} {A₁ : Mat F r p} {w₁ : Fin p → ℤ}
  {K : Selection p} {T : Selection r} {L₁ : Prices r e}
  {l₁ u : Ordinary.Answer}
  {z₀ z₁ : Depot F} {x₀ x₁ : Tableau F} {v₀ v₁ : Addr}
  {d₁ d₂ : Packing.IndexStack F}
open NR53.Wedge.Spin.Fold

structure Passport (n r p : ℕ) (z : Depot F) (x : Tableau F) (v : Addr) : Prop where
  size : z.1.1.1.1.1 = n
  marks : Pinned n z v
  sums : ∀ i : Fin n, Pile.Sums i.val (z.2 i.val)
  prices : Quotes.Exact n (Branched.start z 0) x.2
  archive : ∃ k, Twig.Archive (Branched.start z 0) k (readable n x)
  depth : ∀ i : Fin n, TrueDepth (z.2 i.val)
  real : ∀ (T : Selection r) (a : Layout p T n), Names a v →
    ∀ i : Fin n, 3 < (z.2 i.val).2.1 → i ∈ Set.range a.leg
  label : ∀ (T : Selection r) (a : Layout p T n), Names a v →
    ∀ j b, 0 < (z.2 (a.leg (j,b)).val).2.1 →
      bottom (Branched.start z 0) (a.leg (j,b)) = (a.leg (j,true)).val

theorem passport (a : Branched.Full A w L J S l (z,x,v) d₀)
    (b : anchored z) (s : z.1.1.1.1.1 = n) (c : Rounds.Summed z)
    (o : Bound.Broad n (Branched.start z 0)) (g : Pinned n z v) : Passport n r p z x v := by
  obtain ⟨_,q,k⟩ := represented a b s o
  refine ⟨s,g,fun i => c _ (i.isLt.trans_eq s.symm),quote a s,q,fun i => (k i).2,?_,
    fun _ _ l => pinned_real a b o l g s⟩
  intro T a h i m
  obtain ⟨⟨j,b⟩,e⟩ := (k i).1 m
  refine ⟨(j,b),Fin.ext ?_⟩
  cases b
  · exact (h.tip _).symm.trans e
  exact (h.other _).symm.trans e

end Logbook
end NR15.Root.High
