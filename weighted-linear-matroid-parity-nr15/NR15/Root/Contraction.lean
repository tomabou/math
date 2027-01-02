import NR15.Root.Exact

/-! From arbitrary choices of the local raw witnesses to a
multilinear root scalar. The order of factors is fixed once and
for all. No commutativity of the exterior algebra is used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tags
open NR53 NR53.Wedge NR53.Wedge.Recover Finset
variable {F I L H : Type} [Field F] [DecidableEq L] {Q : H → Tagged F I L}
  {owner : L → H} {T : Set H}
abbrev Channel (F I : Type) [Field F] := Ext F (I → F)

section
variable {J E : Type} [DecidableEq J] [Ring E] [Algebra F E]

def contract [Fintype J] (f : E →ₗ[F] F) (v : J → E) :=
  f ((univ.toList.map v).prod)

theorem skip (l : List J) (v : J → E) (i : J) (x : E) (n : i ∉ l) :
    l.map (Function.update v i x) = l.map v := by
  exact List.map_congr_left fun j hj => Function.update_of_ne (fun e : j = i => n (e ▸ hj)) _ _

theorem separate [Fintype J] (f : E →ₗ[F] F) :
    Slots.Separate F (contract (J:=J) f) := by
  intro v i
  let l : List J := univ.toList
  have n := nodup_toList (univ : Finset J)
  have m : i ∈ l := mem_toList.mpr (mem_univ _)
  obtain ⟨a,b,e⟩ := List.append_of_mem m
  change l.Nodup at n
  rw [e,List.nodup_append,List.nodup_cons] at n
  have na : i ∉ a := fun h => n.2.2 _ h _ (by simp) rfl
  let left := (a.map v).prod
  let right := (b.map v).prod
  refine ⟨f.comp ((LinearMap.mulLeft F left).comp (LinearMap.mulRight F right)),?_⟩
  intro y
  change f (left*(y*right)) = f ((l.map _).prod)
  rw [e,List.map_append,List.prod_append,List.map_cons,Function.update_self,List.prod_cons,
    skip a _ _ _ na,skip b _ _ _ n.2.1.1]

end

def Local (Q : H → Tagged F I L) (O : L → ↥T)
    (raw : ↥T → Finset L → Channel F I) :=
  ∀ j D, (∀ i ∈ D, O i = j) → ∃ w b x, Q j.val D w b x (raw j D)

theorem All.local (m : All Q owner T) (ok : ∀ i, owner i ∈ T) :
    ∃ raw, Local Q (fun i => ⟨owner i,ok i⟩) raw := by
  classical
  have choose (j : ↥T) (D : Finset L) : ∃ y,
      (∀ i ∈ D, (⟨owner i,ok i⟩ : ↥T) = j) → ∃ w b x, Q j.val D w b x y := by
    by_cases e : ∀ i ∈ D, (⟨owner i,ok i⟩ : ↥T) = j
    · obtain ⟨w,x,b,y,r⟩ := m _ j.property D (fun _ h => congrArg Subtype.val (e _ h))
      exact ⟨y,fun _ => ⟨w,b,x,r⟩⟩
    exact ⟨0,fun h => False.elim (e h)⟩
  choose raw h using choose
  exact ⟨raw,h⟩

section
variable [DecidableEq H] [Fintype ↥T] [Fintype L] {O : L → ↥T}
  {raw : ↥T → Finset L → Channel F I}

theorem cover (O : L → ↥T) (J : Finset L) :
    univ.biUnion (fun i => piece O i J) = J := by
  ext j
  simp [mem_piece]

theorem Local.collect (m : Local Q O raw) (J : Finset L) :
    ∃ w b x, Use Q T J w b x ((univ.toList.map (Slots.response O raw J)).prod) := by
  let v := Slots.response O raw J
  have aux (l : List ↥T) (d : l.Nodup) (Y : Set H) (s : ∀ i ∈ l, i.val ∈ Y) :
      ∃ w b x, Use Q Y (l.toFinset.biUnion (fun i => piece O i J)) w b x
        ((l.map v).prod) := by
    induction l generalizing Y with
    | nil =>
      simp only [List.toFinset_nil,biUnion_empty,List.map_nil,List.prod_nil]
      exact ⟨0,0,1,.empty Y⟩
    | cons i l ih =>
      obtain ⟨w,b,x,u⟩ := m i (piece O i J) fun _ z => (mem_piece.mp z).2
      have k := s i (by simp)
      obtain ⟨a,e⟩ := List.nodup_cons.mp d
      have small : ∀ j ∈ l, j.val ∈ Y \ {i.val} := fun j p =>
        ⟨s j (List.mem_cons_of_mem _ p),fun q => a ((Subtype.ext q : j = i) ▸ p)⟩
      obtain ⟨w',b',x',u'⟩ := ih e _ small
      rw [List.toFinset_cons,biUnion_insert,List.map_cons,List.prod_cons]
      exact ⟨_,_,_,Use.take k u u'⟩
  have z := aux univ.toList (nodup_toList _) T (fun i _ => i.property)
  rw [toList_toFinset,cover] at z
  exact z

end
end NR15.Root.Tags
