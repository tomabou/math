import NR15.Root.Lit

/-! The numerical split. The output mask is indexed in physical order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew NR53.Skew.Hubs Matrix Finset NR53.Front
variable {F H U : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {k l : H} {i j : Fin n} {x : Data F} {u : Desk F}

variable [Fintype H] [DecidableEq H]

def pick (a : MapData F) (b : Mem ℕ × Mem ℕ) :=
  bucket (fun _ => 0) (fun i => decide (rateAt a i ≠ 0) && unlit b (markAt a i)) a.1.1.1 0

def write (a : MapData F) (h i : ℕ) :=
  tab false a.1.1.1 fun j =>
    if i = 0 then decide (a.1.2.1 j = a.1.2.1 h)
    else decide (markAt a j = markAt a (i-1))

def run (a : MapData F) (h : ℕ) := write a h (pick a (marks a))

def Split (R : Hubs D H) (y : Mem Bool) :=
  ∃ S : Finset H, S.Nonempty ∧ S ≠ univ ∧ Exposed D.B R.ofAxis R.hub S ∧
    ∀ i : Fin n, y i.val ↔ R.ofAxis i ∈ S

theorem zero_pick (a : InputOK R x) (z : Shows (x,u) g)
    (src : D.c = D.B (R.hub (R.ofAxis i))) (d : R.ofAxis i ≠ l)
    (p : pick (x,u) (marks (x,u)) = 0)
    (n₀ : NeutralFree D.B R.ofAxis R.hub) (q : R.NoInside D.B) :
    Split R (run (x,u) i.val) := by
  have no : D.c = 0 := by
    by_contra b
    obtain ⟨j,t,m⟩ := existence a z n₀ q b
    apply (show pick (x,u) (marks (x,u)) ≠ 0 from
      bucket_iff.mpr ⟨j.val,by rw [show (x,u).1.1.1 = n from a.length]; exact j.isLt,
       by simp [t,m],rfl⟩) p
  let k := R.ofAxis i
  refine ⟨{k},singleton_nonempty _,fun t =>
    d (mem_singleton.mp (t.symm ▸ mem_univ l : l ∈ ({k} : Finset H))).symm,
    .inr ⟨_,rfl,fun j => congrFun (src.symm.trans no) j⟩,?_⟩
  intro j
  rw [run,p,write,tab_in _ _ (show j.val < (x,u).1.1.1 by rw [a.length];exact j.isLt)]
  rw [ite_eq_left rfl,decide_eq_true_eq]
  simp only [a.hub,Fin.val_inj,mem_singleton]
  exact ⟨fun e => by simpa only [R.own] using congrArg R.ofAxis e,congrArg R.hub⟩

theorem run_correct (a : InputOK R x) (z : Shows (x,u) g)
    (src : D.c = D.B (R.hub (R.ofAxis i))) (d : R.ofAxis i ≠ l)
    (n₀ : NeutralFree D.B R.ofAxis R.hub) (q : R.NoInside D.B) :
    Split R (run (x,u) i.val) := by
  classical
  by_cases p : pick (x,u) (marks (x,u)) = 0
  · exact zero_pick a z src d p n₀ q
  let b := marks (x,u)
  let f := fun j => decide (rateAt (x,u) j ≠ 0) && unlit b (markAt (x,u) j)
  obtain ⟨j,h,t,_,e⟩ := (bucket_good (fun _ => 0) f x.1.1 0).resolve_left (fun m => p m.1)
  rw [a.length] at h
  let r : Fin n := ⟨j,h⟩
  let k := R.ofAxis r
  have m := Bool.and_eq_true _ _ |>.mp t
  have good : ¬ E.dark k := by
    rw [← motion (g:=g) (i:=r),← z.speed]
    exact of_decide_eq_true m.1
  have un : unlit (marks (x,u)) (g.pin k).val := by
    rw [show (g.pin k).val = markAt (x,u) j from (z.pin r).symm]
    exact m.2
  have off (j) (m : j ∉ scope E k) (x) (u : space E k x) : D.B j ⬝ᵥ x = 0 :=
    dim a z un good m x u
  have self : k ∈ group E k := mem_filter.mpr ⟨mem_univ _,E.eqv.refl k⟩
  refine ⟨group E k,⟨_,self⟩,?_,?_,?_⟩
  · intro all
    have p := origin n₀ src E
    have b : R.ofAxis i ∈ group E k := all.symm ▸ mem_univ _
    exact good ((E.singleton (E.eqv.symm (mem_filter.mp b).2) (E.inactive p)) ▸ p)
  · by_cases full : E.full k
    · left
      have u : region R.ofAxis (group E k) = scope E k := by
        ext; simp [region,group]
      rw [u]
      exact rankone (c:=E.row k) (fun j e x g => off j (mem_compl.mp e) _
        (by rw [space,ite_eq_left full]; exact g))
    right
    refine ⟨k,?_,?_⟩
    · ext i
      exact ⟨fun e => mem_singleton.mpr (E.singleton (mem_filter.mp e).2 full).symm,
        fun e => (mem_singleton.mp e).symm ▸ self⟩
    intro j
    by_cases v : j ∈ scope E k
    · exact q _ _ ((R.own k).trans (E.singleton (mem_scope.mp v) full))
    have b := off _ v (axis F (R.hub k)) (by rw [space,ite_eq_right full]; exact lone_axis _)
    rw [dot_axis] at b
    rw [D.form.entry,b,neg_zero]
  intro k'
  change pick (x,u) (marks (x,u)) = j+1 at e
  rw [run,e,write,tab_in _ _ (show k'.val < (x,u).1.1.1 by rw [a.length];exact k'.isLt)]
  simp only [Nat.add_sub_cancel,show (j+1=0) = False by simp,ite_false,group,mem_filter,
    mem_univ,true_and]
  rw [decide_eq_true_eq,z.pin,z.pin r,Fin.val_inj]
  exact marker

end NR15.Root.Path
