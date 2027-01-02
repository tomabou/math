import NR15.Root.HiSprout

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Twig
open NR53.Front NR53.Phys NR53.Branched NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR53.Branched.Rescan.Period NR53.Phys.Reader NR15.Mast
variable {F : Type} [Field F] [DecidableEq F] {n r p h : ℕ} {A : Mat F r p}
  {J : Selection p} {S : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {C : Matrix (Fin n) (Fin n) F} {i : Fin n}
  {z : Depot F}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {M : Fin n → Fin n}
  {g : ↥S → Fin n} {τ : Reprice.Task (Ordinary.Name p S) n} {q : Fin n → ℤ}

theorem archive (z₀ : Source A w J S τ C q z)
    (c : Branched.Chart A w J S L z R P f M g)
    (a : Bands.Level.Sound n (start z 0)) (o : Bound.Broad n (start z 0)) :
    Archive (start z 0) (Recording.label τ) C := by
  refine ⟨a,Reader.binary τ,o,?_⟩
  intro i
  have t := z₀.raw c
  have h := (Phys.printed (z:=start z 0) c.stack.root.data).1
  obtain ⟨u,b⟩ := z₀.filed.trace.physical
  have v := t.saved (R.ofAxis i)
  have e : Bands.Level.region n (start z 0) i = {j | R.ofAxis j = R.ofAxis i} := by
    ext l
    simp [Bands.Level.region,h,home_iff]
  have m := (Bands.Level.first_cell (i:=i) a.own
    (show i ∈ Bands.Level.cell (start z 0) 0 (currentPin n (start z 0) i) from ⟨Nat.zero_le _,a.own _⟩)).2
  refine ⟨m.symm,_,evalAt n z.1.1.2,Front.paint n (start z 0).1.1,P (R.ofAxis i),_,⟨m.symm,fun _ _ => Pile.Same.refl _⟩,?_,fun i _ => t.depth i,b.here i⟩
  rw [e,h]
  exact v

end Twig
end NR15.Root.High
