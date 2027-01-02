import NR15.Root.HallTuning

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
include y₀

theorem File.reuse (d : Seed h ρ V e J X) (x : Path.Choice h id X) (p : i ∈ J)
    (a : (X ∩ (e i).area).Nonempty) :
    ∃ k ∈ V, (e k).area = (e i).area ∧ Tuning e J X k := by
  have r (k) (u : (e k).area = (e i).area) (z : i ≤ k) :
      ∀ j ∈ J, (e j).area = (e k).area → j ≤ k := by
    intro j m t
    rw [y₀.same_location (d.sub.trans y₀.sub) d.apart m p (t.trans u)]
    exact z
  by_cases n : (e i).tier = true
  · exact ⟨_,d.sub p,rfl,fun _ _ _ _ _ _ _ => .inl p,fun u => False.elim (u n),
      r i rfl le_rfl⟩
  have z := y₀.valid _ (d.sub p)
  obtain ⟨T,l,m,q⟩ := Valid_second z n
  rw [q] at a z
  obtain ⟨j,u,v,b⟩ := UnitStar.subset z.1 x a
  obtain ⟨k,g,h,c⟩ := y₀.raise d p q u v b
  have t : (e k).area = (e i).area := by rw [q,h]; rfl
  refine ⟨k,g,t,?_,?_,r k t c⟩
  · intro _ _ _ _ _ _ k
    rw [h] at k
    contradiction
  intro _
  rw [domain,h]
  exact b

theorem File.find (d : Seed h ρ V e J X) (x : Path.Choice h id X) (p : i ∈ V)
    (a : (X ∩ (e i).area).Nonempty) :
    ∃ k ∈ V, (e k).area = (e i).area ∧ Tuning e J X k := by
  by_cases n : ∃ j ∈ J, (e j).area = (e i).area
  · obtain ⟨j,t,y⟩ := n
    rw [← y] at a ⊢
    exact y₀.reuse d x t a
  have r (k) (u : (e k).area = (e i).area) :
      ∀ j ∈ J, (e j).area = (e k).area → j ≤ k :=
    fun j m t => False.elim (n ⟨j,m,t.trans u⟩)
  by_cases v : (e i).tier = true
  · obtain ⟨T,l,f,L,u,N,q⟩ := unpack v
    obtain ⟨k,g,A,w,y⟩ := y₀.base _ p _ _ _ _ _ _ q
    have t : (e k).area = (e i).area := by rw [q,y]; rfl
    refine ⟨k,g,t,?_,fun z => False.elim (z (by rw [y]; rfl)),r k t⟩
    intro _ _ _ _ _ _ h
    rw [y] at h
    cases h
    exact .inr rfl
  have z := y₀.valid _ p
  obtain ⟨T,l,m,q⟩ := Valid_second z v
  rw [q] at a z
  obtain ⟨j,u,b,c⟩ := UnitStar.subset z.1 x a
  obtain ⟨k,g,h,_,_⟩ := y₀.second _ p _ _ _ q _ u b
  have t : (e k).area = (e i).area := by rw [q,h]; rfl
  refine ⟨k,g,t,?_,?_,r k t⟩
  · intro _ _ _ _ _ _ l
    rw [h] at l
    contradiction
  intro _
  rw [domain,h]
  exact c

end NR15.Root.Hall
