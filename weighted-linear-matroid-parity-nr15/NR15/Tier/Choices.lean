import NR15.Tier.Children

/-! Turning ordered products into a set of candidates with distinct
owners. Child pairs are degree two, so the product is order independent. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
open Finset Submodule
variable {F I C L H : Type} [Field F] [DecidableEq I]
  {o : C → H} {stem : H → I} {v : C → I → F} {label : C → Finset L}
  {r : C → ℤ} {Q : H → Tagged F I L} {T : Set H}

abbrev Choice (o : C → H) := {A : Finset C // Set.InjOn o A}

def choices (o : C → H) : Choice o := ⟨∅,by simp⟩

def amount (r : C → ℤ) (a : Choice o) := ∑ i ∈ a.val, r i

def members [DecidableEq L] (label : C → Finset L) (a : Choice o) :=
  a.val.biUnion label

def product (u : C → Channel F I) (a : Choice o) := (a.val.toList.map u).prod

theorem choice_nodup (a : Choice o) : (a.val.toList.map o).Nodup :=
  a.val.nodup_toList.map_on fun _ h _ g => a.property (mem_toList.mp h) (mem_toList.mp g)

omit [DecidableEq I] in
theorem commute_vec (a b c : I → F) :
    gen F c * (gen F a * gen F b) = gen F a * gen F b * gen F c := by
  rw [← mul_assoc,gen_swap c a,neg_mul,mul_assoc,gen_swap c b,mul_neg,neg_neg,mul_assoc]

theorem letter_commute (i j : C) :
    letter o stem v j * letter o stem v i = letter o stem v i * letter o stem v j := by
  change gen F (axis F (stem (o j))) * gen F (v j) *
    (gen F (axis F (stem (o i))) * gen F (v i)) = _
  rw [mul_assoc,commute_vec,← mul_assoc,commute_vec,mul_assoc]
  rfl

theorem reorder (o : C → H) (stem : H → I) (v : C → I → F)
    {l t : List C} (h : List.Perm l t) :
    (l.map (letter o stem v)).prod = (t.map (letter o stem v)).prod := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp only [List.map_cons,List.prod_cons,ih]
  | swap i j l =>
    simp only [List.map_cons,List.prod_cons,← mul_assoc]
    rw [letter_commute i j]
  | trans _ _ p q => exact p.trans q

section
variable [DecidableEq C]

def fromList (o : C → H) (l : List C) (h : (l.map o).Nodup) : Choice o :=
  ⟨l.toFinset,fun _ a _ b => List.inj_on_of_nodup_map h
    (List.mem_toFinset.mp a) (List.mem_toFinset.mp b)⟩

theorem product_list (o : C → H) (stem : H → I) (v : C → I → F)
    (l : List C) (h : (l.map o).Nodup) :
    product (letter o stem v) (fromList o l h) = (l.map (letter o stem v)).prod := by
  apply reorder
  exact (List.perm_ext_iff_of_nodup (nodup_toList _) (List.Nodup.of_map _ h)).mpr
    (fun _ => by simp [fromList])

theorem above_of_runs {M : Type} [AddCommGroup M] [Module F M]
    (f : Channel F I →ₗ[F] M) {d : ℤ} {x : Channel F I}
    (e : x ∈ span F (runs o (letter o stem v) r T d)) :
    f x ∈ above F (f ∘ (product (o := o) (letter o stem v))) (amount r) d := by
  refine (show span F (runs o (letter o stem v) r T d) ≤
      (above F (f ∘ (product (o := o) (letter o stem v))) (amount r) d).comap f
      from span_le.mpr ?_) e
  rintro _ ⟨l,h,_,p,rfl⟩
  rw [← product_list o stem v l h]
  exact mem_above (y := fromList o l h) (w := amount r) F _
    (by rw [amount,fromList,List.sum_toFinset _ (List.Nodup.of_map _ h)];exact p)

omit [DecidableEq I] in
theorem Emits.chosen [DecidableEq L] {u : C → Channel F I} (m : Emits Q T o u r label)
    (a : Choice o) :
    amount r a = ((members label a).card:ℤ) ∧
      ∃ c : F, c ≠ 0 ∧ ∃ w b x, Use Q T (members label a) w b x (c • product u a) := by
  have h := choice_nodup a
  have p := m.price h
  rw [pack_eq,← List.sum_toFinset _ (nodup_toList _),toList_toFinset] at p
  have g := m.realize h
  rw [pack_eq,toList_toFinset] at g
  exact ⟨p,g⟩

end
end NR15.Tier.Tree
