import NR15.Root.HiCensus
import NR15.Root.HiVoyage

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

structure Save (n : ℕ) (z₀ z : Depot F) (x : Tableau F) : Prop where
  book : Catalog n (Branched.start z₀ 0) (initialArchive z₀)
  guide : Guide n (initialArchive z₀) (initialArchive z) x 2
  age : ∀ i : Fin n, count (initialArchive z) i (initialArchive z).1 ≤
    count (initialArchive z₀) i (initialArchive z₀).1 + 2

theorem save (a₀ : Branched.Full A w L J S l₁ (z₀,x₀,v₀) d₁)
    (b₀ : anchored z₀) (c₀ : Rounds.Summed z₀)
    (o₀ : Bound.Broad n (Branched.start z₀ 0))
    (s₀ : Cedar.Canonical z₀) (u₀ : Cedar.Unique z₀)
    (a : Branched.Full A₁ w₁ L₁ K T l (z,x,v) d₀)
    (b : anchored z) (c : Rounds.Summed z)
    (m : Ride n z₀ z) : Save n z₀ z x := by
  have r₀ := catalog a₀ c₀ m.old
  have r := catalog a c m.size
  have p := shelter r₀ r (sound a₀ b₀ m.old) (sound a b m.size) m.travel
  refine ⟨r₀,⟨p.shadow,(represented a₀ b₀ m.old o₀).1,u₀ n m.old,?_⟩,fun i => (p.cap i).2⟩
  intro
  obtain ⟨y,e,l,k,b₁⟩ := s₀ n m.old
  refine ⟨y,e,k,?_,?_⟩
  · intro j d
    exact b₁ j (d.trans_eq (congrArg Prod.fst e.symm))
  intro i v
  rw [r₀.height] at v
  exact (l i).trans ((m.price i ((by decide : 2 < 2+1).trans v)).symm.trans (quote a m.size i).symm)

end Logbook
end NR15.Root.High
