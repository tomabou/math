import NR15.Root.RealmScope

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}

variable (w : Realm rank o a S h)
include w

theorem Realm.atTip (m : tip I b i ∈ S) :
    h (tip I b i) = pivot I o a i ∧ rank i (a i) < rank i (b i) := by
  obtain ⟨j,c,d,_,r,z⟩ := w.form _ m
  obtain ⟨rfl,e⟩ := tip_eq.mp (z.resolve_left tip_pivot)
  exact ⟨r,by rw [e]; exact d⟩

theorem Realm.fresh (m : tip I b i ∈ S) : a i ≠ b i :=
  fun x => (w.atTip m).2.ne (congrArg _ x)

theorem Realm.hub (m : x ∈ S) : h x ∈ S := w.all _ m _ (w.idem _)

theorem Realm.atPivot (m : pivot I o a i ∈ S) :
    h (pivot I o a i) = pivot I o a i ∧ ∃ b, tip I b i ∈ S := by
  obtain ⟨j,c,_,r,d,z⟩ := w.form _ m
  obtain rfl := pivot_eq.mp (z.resolve_right pivot_tip)
  exact ⟨d,c,r⟩

theorem Realm.pair (m : tip I b i ∈ S) : pivot I o a i ∈ S :=
  (w.atTip m).1 ▸ w.hub m

theorem Realm.left (m : x ∈ S) (u : x ≠ h x) : ∃ i b, x = tip I b i := by
  obtain ⟨i,b,_,_,d,z⟩ := w.form _ m
  exact ⟨_,_,z.resolve_left (fun e => u (e.trans d.symm))⟩

theorem Realm.avoid : unit Y k ∉ S := by
  intro m
  obtain ⟨i,b,_,_,_,d⟩ := w.form _ m
  simp [pivot,hub,tip,unit,plug,eq_ite_iff] at d

theorem Realm.disjoint : Disjoint S (namesOf Y W) := by
  refine disjoint_left.mpr ?_
  intro x m t
  obtain ⟨k,_,rfl⟩ := mem_image.mp t
  exact w.avoid m

theorem Realm.sorts (m : x ∈ S) :
    ∃ j, h j = h x ∧ j ≠ h x := by
  obtain ⟨i,b,_,q,d,_⟩ := w.form _ m
  rw [d]
  exact ⟨_,(w.atTip q).1,tip_pivot⟩

theorem Realm.slice (t : T ⊆ S) (o₀ : AllOrNone h T) : Realm rank o a T h := by
  refine ⟨w.idem,o₀,w.ranked,?_⟩
  intro x m
  obtain ⟨i,b,y,u,e,d⟩ := w.form _ (t m)
  exact ⟨_,_,y,o₀ _ m _ ((w.atTip u).1.trans e.symm),e,d⟩

end NR15.Root.Board
