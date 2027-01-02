import NR15.Root.HallArea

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

theorem File.zero_later (m : i ∈ R) (n : j ∈ R) (t : i < j)
    (d : Disjoint (e i).area (e j).area)
    (q : Unseen (domain e i) (weight e i) x) (k : l ∈ (e j).area) : (K *ᵥ x) l = 0 := by
  by_cases z : i ∈ V
  · have r : j ∈ V := by_contra fun u => t.asymm (y₀.order _ n u i z)
    exact y₀.later _ z _ r t d x q l k
  rw [y₀.solo (mem_sdiff.mpr ⟨m,z⟩) q,mulVec_zero]; rfl

theorem File.wall (m : i ∈ R) (n : j ∈ R) (u : i ≠ j)
    (d : Disjoint (e i).area (e j).area)
    (q : Unseen (domain e i) (weight e i) x)
    (r : Unseen (domain e j) (weight e j) y) : Hollow.link K x y = 0 := by
  rcases lt_or_gt_of_ne u with t|t
  · rw [Hollow.link,y₀.yard.form.skew,dot_on (b:=0)
      (r.1.mono (y₀.contains n)) (fun _ l => y₀.zero_later m n t d q l),dotProduct_zero,neg_zero]
  rw [Hollow.link,dot_on (b:=0)
    (q.1.mono (y₀.contains m)) (fun _ l => y₀.zero_later n m t d.symm r l),dotProduct_zero]

theorem File.entry (m : i ∈ R) (n : j ∈ R)
    (d : Disjoint (e i).area (e j).area) :
    logical K e v j i = (K *ᵥ v j) (out e i) := by
  rw [logical,Tilt.col,patchRow,ite_eq_right (y₀.distinct m n d)]; rfl

theorem File.triangle (p : ∀ j ∈ V, Unseen (domain e j) (weight e j) (v j)) :
    Triangle R V (logical K e v) := by
  intro j q i m t
  rcases y₀.equalArea m (y₀.sub q) with d|d
  · have z := y₀.distinct m (y₀.sub q) d
    have k : j ≠ i := fun x => z (by rw [x])
    rw [y₀.entry m (y₀.sub q) d]
    exact y₀.zero_later (y₀.sub q) m (lt_of_le_of_ne t k) d.symm (p j q) (y₀.atPin m)
  rw [logical,Tilt.col,patchRow,ite_eq_left d,zero_dotProduct]

theorem File.sees (m : i ∈ V) : Unseen (domain e i) (weight e i) (incoming e i) :=
  (y₀.valid _ m).sees y₀.yard (y₀.bounded _ m)

theorem File.dag : Triangle R V (logical K e (incoming e)) := y₀.triangle (fun _ m => y₀.sees m)

end NR15.Root.Hall
