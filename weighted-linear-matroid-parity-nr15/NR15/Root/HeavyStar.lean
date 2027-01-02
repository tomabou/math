import NR15.Root.StepOrder

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

open DNS.Spine DNS
variable {X Y Z : Finset I} {W : Set (I → F)}
  {L M : List (Section I F)} {l : Section I F}

theorem unit_closed (v : UnitStar h i S) : AllOrNone h S :=
  fun _ a _ b => (v.2 _).mpr (b.trans ((v.2 _).mp a))

theorem pair_push (a : Alt K) (w : Hit K Q (K i) (K j)) (v : Flat K Q) :
    Nonsingular K ({i,j} ∪ Q) := by
  have z := (hit_iff (r:=K j i) v a).mp w
  let l := (fun x : ↥Q => x.val)
  let p := NR53.Skew.push i j l
  have m := (range_regular _ _).mp ((a.test_push i j l).mp z)
  have e : Set.range p = (↑({i,j} ∪ Q) : Set I) := by
    ext t
    simp only [Set.mem_range,mem_coe,mem_union,mem_insert,mem_singleton]
    constructor
    · rintro ⟨(_|_|q),rfl⟩
      · exact .inl (.inr rfl)
      · exact .inl (.inl rfl)
      exact .inr q.property
    rintro ((rfl|rfl)|q)
    · exact ⟨some none,rfl⟩
    · exact ⟨none,rfl⟩
    exact ⟨some (some ⟨t,q⟩),rfl⟩
  obtain ⟨_,r⟩ := m; rw [e] at r; exact r

theorem heavy_direct (s : Stars K h) (v : UnitStar h i S)
    (d : Disjoint S T) (o : AllOrNone h T) :
    Later K (Space K h T (K i)) S := by
  intro x u j m
  by_cases r : i = j
  · subst j; exact Space.orth s u
  apply u
  intro Y t e
  have q := choice_union (unit_closed v) o
    (insert_subset v.mem (singleton_subset_iff.mpr m)) t.1 d
    (Path.one_choice v.1 ((v.2 j).mp m) (Ne.symm r)) t.2.1
  exact s.fresh _ q (t.2.2.mono subset_union_right)
    (pair_push s.form e (flat_choice s t.2.1 t.2.2))

theorem heavy_start (s : Stars K h) (v : UnitStar h i S)
    (d : Disjoint S T) (o : AllOrNone h T) (r : Reached K h T (K i) T L U) :
    OrderedParts K h T.card (T ∪ S) (L ++ [.second S i]) U := by
  have z := r.order s d.symm le_rfl (heavy_direct s v d o)
    (fun _ _ q => ⟨i,v.mem,q⟩)
  have t := d.mono_right r.narrow
  have e : (U ∪ S) \ S = U := by rw [union_sdiff_right,sdiff_eq_self_of_disjoint t.symm]
  apply z.append
  refine .cons v subset_union_right trivial trivial ?_ (by rw [Section.axes,e]; exact .nil _)
  rw [Section.axes,e]
  rintro x m j u
  obtain rfl : x = axis F i := m
  rw [dot_axis,s.form.entry,r.dark _ u,neg_zero]

end NR15.Root.Flag
