import NR15.Root.HallSlate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y z g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} {u : Flag.Note I F}

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ} (y₀ : File K h ρ S U R V e)
def model (e : ℕ → Role I F) (V : Finset ℕ) (X : Finset I) (i : ℕ) :=
  if i ∈ V then X ∩ (e i).area else domain e i

structure Supply (h : I → I) (R V : Finset ℕ) (e : ℕ → Role I F)
    (J D : Finset ℕ) (X : Finset I) (H : Finset ℕ) : Prop where
  sub : H ⊆ R
  away : Separated e H
  proper : Proper h H V e (model e V X)
  units : H \ V = D
  slate : Slate e V J X (H ∩ V)
  all : (H ∩ V).biUnion (model e V X) = X

include y₀

theorem File.supply (d : Seed h ρ V e J X) (x : Path.Choice h id X)
    (s : X ⊆ S) (l : D ⊆ R \ V) : ∃ H, Supply h R V e J D X H := by
  obtain ⟨H,z⟩ := y₀.slate d x
  have m : H ∪ D ⊆ R := union_subset (z.sub.trans y₀.sub) (l.trans sdiff_subset)
  have u : (H ∪ D) ∩ V = H := by
    ext i
    rw [mem_inter,mem_union]
    exact ⟨fun p => p.1.resolve_right fun g => (mem_sdiff.mp (l g)).2 p.2,
      fun p => ⟨.inl p,z.sub p⟩⟩
  have y : (H ∪ D) \ V = D := by
    ext i
    rw [mem_sdiff,mem_union]
    exact ⟨fun p => p.1.resolve_left fun g => p.2 (z.sub g),
      fun p => ⟨.inr p,(mem_sdiff.mp (l p)).2⟩⟩
  refine ⟨_,m,?_,⟨?_,?_,?_⟩,y,by rw [u]; exact z,?_⟩

  · intro i p j q n
    rcases y₀.split _ (m p) _ (m q) n with w|⟨a,b,_⟩
    · exact w
    exact z.apart i (u ▸ mem_inter.mpr ⟨p,a⟩) j (u ▸ mem_inter.mpr ⟨q,b⟩) n
  · intro i p; exact ite_eq_right (mem_sdiff.mp p).2
  · rw [u]
    intro i p
    rw [model,ite_eq_left (z.sub p)]
    exact ⟨inter_subset_right,restrict_choice (y₀.valid _ (z.sub p)).closed x,z.meets i p⟩
  · rw [u]
    intro i p n
    rw [model,ite_eq_left (z.sub p)]
    exact (z.tuned i p).2.1 n
  rw [u]
  ext i
  constructor
  · intro a
    obtain ⟨j,p,w⟩ := mem_biUnion.mp a
    rw [model,ite_eq_left (z.sub p)] at w
    exact (mem_inter.mp w).1
  intro a
  obtain ⟨j,p,q⟩ := y₀.covered _ (s a)
  obtain ⟨k,r,h⟩ := z.covers _ p ⟨i,mem_inter.mpr ⟨a,q⟩⟩
  refine mem_biUnion.mpr ⟨k,r,?_⟩
  rw [model,ite_eq_left (z.sub r),h]
  exact mem_inter.mpr ⟨a,q⟩

end NR15.Root.Hall
