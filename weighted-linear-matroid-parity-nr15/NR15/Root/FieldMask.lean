import NR15.Root.FieldSame

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fieldwork
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T U Q R X Y Z : Finset I}
    {h k : I → I} {ρ : I → ℕ} {i j l : I}
    {x y f g : I → F}

variable {L : Flag.Sequence I F}

theorem Same.normal (a : Same K h B k S) (d : Normal K h S f ρ L) : Normal B k S f ρ L := by
  change Flag.Ordered _ _ _ _ at d
  refine ⟨fun _ y _ t => d.skip _ y _ (a.symm.won t),
    fun _ _ _ g _ y n => a.won (d.found _ _ _ g _ y n),?_⟩
  intro P v D g t y n X w m
  obtain ⟨_,⟨l,_⟩,_⟩ := d.found _ _ _ g t y n
  have r := a.symm.won m
  exact d.forward _ _ _ g _ y n _ (reweak w (fun _ q => (a.own _ (l.1 q)).symm)
    (fun _ q => (a.own _ (r.hit.1.1 q)).symm)) r

def mask (K : Matrix I I F) (h : I → I) : Matrix I I F :=
  Matrix.of fun i j => if h i = h j then 0 else K i j

theorem mask_alt (a : Alt K) (h : I → I) : Alt (mask K h) := by
  apply Wedge.alt_of_entries
  · simp [mask]
  intro i j
  by_cases m : h i = h j
  · simp [mask,m]
  simp only [mask,Matrix.of_apply,ite_eq_right m,ite_eq_right (Ne.symm m)]
  exact a.entry i j

theorem Yard.same (a : Yard K h S) : Same K h (mask K h) h S := by
  refine ⟨a.idem,a.idem,fun _ _ => rfl,?_⟩
  intro X v i m j n
  simp only [mask,Matrix.of_apply]
  split
  · rename_i e
    obtain ⟨l,p,_,t⟩ := v.2.1 i m
    obtain u|u := (t _ rfl).mp m
    · change i = h i at u
      rw [u,e,a.pin (v.1 n)]
    obtain g|g := (t _ e.symm).mp n
    · change j = h i at g
      rw [g,a.form.entry,a.pin (v.1 m),neg_zero]
    rw [g,u,a.form.diagonal]
  rfl

theorem Same.localize (a : Same K h B k S) (m : T ⊆ S) : Same K h B k T :=
  ⟨a.old,a.now,fun _ p => a.own _ (m p),fun _ p => a.value _ ⟨p.1.trans m,p.2⟩⟩

end NR15.Root.Fieldwork
