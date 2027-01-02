import NR15.Root.HallFile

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

variable (y₀ : File K h ρ S U R V e)

include y₀

theorem File.ends (m : i ∈ R) : End (domain e i) (weight e i) (axis F (out e i)) := by
  by_cases v : i ∈ V
  · exact (y₀.valid _ v).endAt
  obtain ⟨l,_,t⟩ := y₀.source i (mem_sdiff.mpr ⟨m,v⟩)
  simp [domain,weight,out,t,zone,Role.control,pin,area]
  exact ⟨on_axis (mem_singleton_self _),by rw [axis_dot]; simp [axis]⟩

theorem File.contains (m : i ∈ R) : domain e i ⊆ (e i).area := by
  by_cases v : i ∈ V
  · exact (y₀.valid _ v).contained
  obtain ⟨l,_,t⟩ := y₀.source i (mem_sdiff.mpr ⟨m,v⟩)
  rw [domain,t]
  exact Subset.refl _

theorem File.atPin (m : i ∈ R) : out e i ∈ (e i).area := by
  apply y₀.contains m
  by_contra n
  have g := (y₀.ends m).on (out e i) n
  simp [axis] at g

theorem File.nonempty (m : i ∈ R) : (e i).area.Nonempty :=
  ⟨_,y₀.atPin m⟩

theorem File.distinct (m : i ∈ R) (_n : j ∈ R) (d : Disjoint (e i).area (e j).area) :
    (e i).area ≠ (e j).area := fun w =>
  disjoint_left.mp d (y₀.atPin m) (w ▸ y₀.atPin m)

theorem File.equalArea (m : i ∈ R) (n : j ∈ R) :
    Disjoint (e i).area (e j).area ∨ (e i).area = (e j).area := by
  by_cases d : i = j
  · exact .inr (by rw [d])
  rcases y₀.split _ m _ n d with t|⟨_,_,t⟩
  · exact .inl t
  have a (o : Role I F) : o.region.axes = o.area := by cases o <;> rfl
  exact .inr (by rw [← a,← a,t])

theorem File.same (m : i ∈ R) (n : j ∈ R) (g : (e i).area = (e j).area) :
    i = j ∨ i ∈ V ∧ j ∈ V ∧ (e i).region = (e j).region := by
  by_cases d : i = j
  · exact .inl d
  exact .inr ((y₀.split _ m _ n d).resolve_left fun z => y₀.distinct m n z g)

theorem File.zone_source (m : i ∈ R \ V) : domain e i = {out e i} := by
  obtain ⟨l,_,t⟩ := y₀.source i m
  rw [domain,out,t]
  rfl

theorem File.solo (m : i ∈ R \ V) (g : Unseen (domain e i) (weight e i) x) : x = 0 := by
  have r := (y₀.ends (mem_sdiff.mp m).1).norm
  have p := g.1
  rw [y₀.zone_source m] at p
  have k := g.2
  have u := Bay.singleton p
  rw [u,dotProduct_smul,r,smul_eq_mul,mul_one] at k
  exact u.trans (by rw [k,zero_smul])

end NR15.Root.Hall
