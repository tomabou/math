import NR53.GateFamily
import NR53.Relay

/-! Exterior evaluation with forced singleton axes is exactly
regularity of the physical submatrix on their union with the ports. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p s : I → ℤ}
  {B E : Form F (I → F)} {P : H → FamilyOut F I} {S : Set H}
  {Z : Finset I} {w b : ℤ} {x y : Ext F (I → F)}

section
variable {V K : Type} {Q : Finset U}
open Classical

omit [Fintype I] [DecidableEq I] in
theorem word_sub (v : V → I → F) (f : K → V) (l : List K) :
    word F v (l.map f) = word F (v ∘ f) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,word,word,ih]; rfl

theorem joined_test [Fintype V] [Fintype K] (u : V → I) (v : K → I)
    {l : List V} {t : List K} (a : l.Nodup) (b : t.Nodup)
    (c : ∀ i, i ∈ l) (d : ∀ i, i ∈ t) (h : Alt D.B) :
    vac ((matrixForm h).C (word F (axis F ∘ u) l * word F (axis F ∘ v) t)) ≠ 0 ↔
    Function.Injective (Sum.elim u v) ∧ NonsingularOn D.B (Set.range (Sum.elim u v)) := by
  let f := Sum.elim u v
  let m : List (V ⊕ K) := l.map Sum.inl ++ t.map Sum.inr
  have n : m.Nodup := by
    apply List.Nodup.append (a.map Sum.inl_injective) (b.map Sum.inr_injective)
    intro j p q
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp p
    obtain ⟨y,_,e⟩ := List.mem_map.mp q
    cases e
  have g : ∀ i, i ∈ m := by rintro (i|i) <;> simp [m,c,d]
  have q : word F (axis F ∘ f) m =
      word F (axis F ∘ u) l * word F (axis F ∘ v) t := by
    unfold m
    rw [word_append,word_sub,word_sub]
    rfl
  have e : (matrixForm h).table (axis F ∘ f) = D.B.submatrix f f := by
    ext i j
    exact matrix_at h (f i) (f j)
  rw [← q,Form.paired _ _ n g,e,range_regular]

def injectPorts (R : Hubs D H) (Z : Finset I) (Q : Finset U) : ↥Z ⊕ Ports Q → I :=
  Sum.elim Subtype.val (R.port Q)

def invertible (R : Hubs D H) (Z : Finset I) (Q : Finset U) :=
  Function.Injective (injectPorts R Z Q) ∧
    NonsingularOn D.B (Set.range (injectPorts R Z Q))

theorem lift_full {l : List V} {T : Finset V} (a : l.Nodup) (b : ∀ i, i ∈ l ↔ i ∈ T) :
    ∃ m : List ↥T, m.map Subtype.val = l ∧ m.Nodup ∧ ∀ i, i ∈ m := by
  obtain ⟨m,rfl⟩ := list_lift l (fun i => (b i).mp)
  refine ⟨m,rfl,a.of_map,?_⟩
  intro i
  obtain ⟨j,u,e⟩ := List.mem_map.mp ((b _).mpr i.property)
  exact Subtype.ext e ▸ u

theorem with_units {l : List U} (a : l.Nodup) (b : ∀ i, i ∈ l ↔ i ∈ Q) :
    testAxes (matrixForm D.form) Z (bundle R l) ≠ 0 ↔ invertible R Z Q := by
  obtain ⟨m,rfl,n,t⟩ := lift_full a b
  obtain ⟨k,e,s,d⟩ := lift_full (nodup_toList Z) (fun _ => mem_toList)
  change vac ((matrixForm D.form).C (fixedAxes F Z * bundle R _)) ≠ 0 ↔ _
  rw [fixedAxes,← e,word_sub,bundle_word]
  exact joined_test Subtype.val (R.port Q) s (nodup_double n) d
    (fun ⟨i,b⟩ => (mem_double m i b).mpr (t _)) D.form

end

/-! Interpret both ends of a gate journey by ordinary physical
submatrices. At the start the real charges are still present. -/
section
open Classical
variable {Q : Finset U}

theorem use_ports (a : invertible R Z Q) : Function.Injective (R.port Q) :=
  fun i j h => Sum.inr.inj (@a.1 (Sum.inr i) (Sum.inr j) h)

theorem port_distinct (a : invertible R Z Q) :
    ∀ i ∈ Q.toList, ∀ j ∈ Q.toList, R.tag i = R.tag j → i = j := by
  intro i u j v e
  have b := Hubs.distinct_tag (use_ports a)
  exact congrArg Subtype.val (@b ⟨i,mem_toList.mp u⟩ ⟨j,mem_toList.mp v⟩ e)

def confined (R : Hubs D H) (S : Set H) (Q : Finset U) := ∀ i ∈ Q, R.tag i ∈ S

theorem leaf_sets (R : Hubs D H) (p s : I → ℤ) (S : Set H) (Z : Finset I) (w : ℤ) :
    payable (leaves R p s) S (matrixForm D.form) Z w ↔
      ∃ Q, confined R S Q ∧ invertible R Z Q ∧ ∑ i ∈ Q, pairPrice R p i = w := by
  constructor
  · rintro ⟨_,⟨_,_,v⟩,t⟩
    obtain ⟨l,n,b,rfl,rfl⟩ := leaf_join v
    exact ⟨l.toFinset,fun i h => b i (List.mem_toFinset.mp h),
      (with_units n (fun _ => List.mem_toFinset.symm)).mp t,rfl⟩
  · rintro ⟨Q,c,v,rfl⟩
    have a := from_list (S := S) (p := p) (s := s) Q.nodup_toList
      (fun i d => c i (mem_toList.mp d)) (port_distinct v)
    rw [toList_toFinset] at a
    exact ⟨_,a,(with_units (nodup_toList _) (fun _ => mem_toList)).mpr v⟩

theorem virtual_sets (R : Hubs D H) (S : Set H) (Z : Finset I) :
    (∃ x, Mix (virtuals R) S x ∧ testAxes (matrixForm D.form) Z x ≠ 0) ↔
      ∃ Q, confined R S Q ∧ invertible R Z Q := by
  constructor
  · rintro ⟨_,v,t⟩
    obtain ⟨l,n,b,rfl⟩ := mix_bundle v
    exact ⟨l.toFinset,fun i h => b i (List.mem_toFinset.mp h),
      (with_units n (fun _ => List.mem_toFinset.symm)).mp t⟩
  · rintro ⟨Q,c,v⟩
    exact ⟨_,bundle_mix Q.nodup_toList (fun i d => c i (mem_toList.mp d)) (port_distinct v),
      (with_units (nodup_toList _) (fun _ => mem_toList)).mpr v⟩

end

end NR53.Wedge
