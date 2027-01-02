import NR15.Root.HallPieces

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

/-- An old virtual group is reused at its currently selected position.
A fresh virtual group uses its lowest placeholder. On a genuine star
the physical arm itself determines the position. -/
def Tuning (e : ℕ → Role I F) (J : Finset ℕ) (X : Finset I) (i : ℕ) :=
  (∀ T l f L p N, e i = .first T l f L p N → i ∈ J ∨ N = []) ∧
  ((e i).tier ≠ true → X ∩ (e i).area = domain e i) ∧
  ∀ j ∈ J, (e j).area = (e i).area → j ≤ i

structure Seed (h : I → I) (ρ : I → ℕ) (V : Finset ℕ) (e : ℕ → Role I F)
    (J : Finset ℕ) (X : Finset I) : Prop where
  sub : J ⊆ V
  apart : Separated e J
  weak : ∀ j ∈ J, Weak h ρ (chosen e j) (X ∩ (e j).area)

theorem empty_seed : Seed h ρ V e ∅ X :=
  ⟨empty_subset _, fun _ m => False.elim (notMem_empty _ m),
    fun _ m => False.elim (notMem_empty _ m)⟩

include y₀

theorem File.same_location (s : J ⊆ R) (d : Separated e J)
    (u : i ∈ J) (v : j ∈ J) (q : (e i).area = (e j).area) : i = j :=
  by_contra fun p => y₀.distinct (s u) (s v) (d _ u _ v p) q


theorem File.raise (s : Seed h ρ V e J X) (u : i ∈ J) (q : e i = .second T l m)
    (a : r ∈ T) (n : r ≠ l) (b : X ∩ T = {l,r}) :
    ∃ k ∈ V, e k = .second T l r ∧ i ≤ k := by
  by_cases d : m = r
  · subst m; exact ⟨i,s.sub u,q,le_rfl⟩
  have g := s.weak i u
  have z := y₀.valid _ (s.sub u)
  rw [q] at z
  rw [chosen,q] at g
  change Weak h ρ {l,m} (X ∩ T) at g
  rw [b] at g
  obtain ⟨j,t,_,o⟩ := (g m (by simp)).resolve_left (by simp [d,z.2.2])
  have v := y₀.rank m
  rw [(z.1.2 _).mp z.2.1] at v
  have eq := mem_singleton.mp ((mem_insert.mp t).resolve_left fun e => o.not_ge (e.symm ▸ v))
  subst j
  obtain ⟨k,k₀,f,w,_⟩ := y₀.second _ (s.sub u) _ _ _ q _ a n
  exact ⟨k,k₀,f,(w o).le⟩

end NR15.Root.Hall
