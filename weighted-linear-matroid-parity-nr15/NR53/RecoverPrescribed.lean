import NR53.RecoverReturn
import NR53.RootSets

/-! Recovering a root with arbitrary prescribed singletons. The private form contracts only genuine pairs and never a fixed singleton. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge.Recover
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {P : FamilyOut F I} {p s : I → ℤ} {j : I} {L : Set I}
  {d : F} {z v : I → F} {w b : ℤ} {x : Ext F (I → F)}
open Cofactor
variable {V : Type} [Fintype V] [DecidableEq V]
  {g : V → F} {m : V × Bool → I → F} {l : List V}

section

def privateForm (F I V : Type) [Field F] [Fintype V] [DecidableEq V] :
    Form F (Body F I V) :=
  (matrixForm (slots_alt (fun _ : V => (1:F)))).pull (LinearMap.snd F _ _)

omit [Fintype I] [DecidableEq I] in
theorem private_at (i j : V × Bool) :
    (privateForm F I V).val (seat g m i) (seat g m j) = slots g i j := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  change (matrixForm (slots_alt (fun _ : V => (1:F)))).val
    ((if a then g i else 1) • axis F (i,a)) ((if b then g j else 1) • axis F (j,b)) = _
  rw [map_smul,map_smul,LinearMap.smul_apply,matrix_at,smul_eq_mul,smul_eq_mul]
  by_cases h : i=j
  · subst j;cases a <;> cases b <;> simp [slots]
  · simp [slots,h]

omit [Fintype I] [DecidableEq I] in
theorem private_miss {i : V} (b : Bool) (h : i ∉ l) :
    cut ((privateForm F I V).val (seat g m (i,b))) (word F (seat g m) (doubleList l)) = 0 := by
  apply cut_out
  rintro ⟨j,c⟩ p
  have ne : i ≠ j := fun e => h (e.symm ▸ (mem_double l j c).mp p)
  rw [private_at]
  simp [slots,ne]

def physical (F I V : Type) [Field F] : Body F I V →ₗ[F] (I → F) := LinearMap.fst F _ _

omit [Fintype I] [DecidableEq I] in
theorem private_product (u : l.Nodup) :
    Wedge.push (physical F I V) ((privateForm F I V).C (word F (seat g m) (doubleList l))) =
      product g m l := by
  induction l with
  | nil => simp [word,doubleList,product]
  | cons i l ih =>
    obtain ⟨h,p⟩ := List.nodup_cons.mp u
    rw [doubleList,word,word,Form.expand,Form.expand,← Form.C_cut,private_miss _ h,map_zero,
      add_zero,cut_gen,private_at,← Form.C_cut,private_miss _ h,map_zero,mul_zero,sub_zero]
    simp only [slots,of_apply,ite_true,Bool.false_eq_true,ite_false,map_add,map_mul,map_smul,
      push_gen,ih p,product,pair,add_mul,smul_mul_assoc,one_mul,mul_assoc,add_comm]
    rfl

omit [Fintype I] [DecidableEq I] in
theorem unchanged (u : I → F) :
    (privateForm F I V).val (inject u) = 0 := by
  apply LinearMap.ext
  intro y
  change (matrixForm (slots_alt (fun _ : V => (1:F)))).val 0 y.2 = 0
  rw [map_zero]
  rfl

omit [Fintype I] in
theorem private_root (b : List I) (u : l.Nodup) :
    Wedge.push (physical F I V) ((privateForm F I V).C
      (word F (inject ∘ axis F) b * word F (seat g m) (doubleList l))) =
      word F (axis F) b * product g m l := by
  induction b with
  | nil => simpa only [word,one_mul] using (private_product (g:=g) (m:=m) u)
  | cons i b ih =>
    rw [word,mul_assoc,Form.expand,Function.comp_apply,unchanged,map_zero,
      LinearMap.zero_apply,add_zero,map_mul,push_gen,ih,word,← mul_assoc]
    rfl

end

/-! Index a root table by the prescribed singletons and the chosen pairs, keeping the singleton word in exactly its original order. -/
section

abbrev Main (Z : Finset I) (V : Type) := ↥Z ⊕ V × Bool

def seats (Z : Finset I) (g : V → F) (m : V × Bool → I → F) :
    Main Z V → Body F I V :=
  Sum.elim (fun i => inject (axis F i.val)) (seat g m)

omit [DecidableEq I] [Fintype I] in
def singles (Z : Finset I) : List ↥Z :=
  Z.toList.attachWith (· ∈ Z) (fun _ e => mem_toList.mp e)

omit [DecidableEq I] [Fintype I] in
theorem singles_eq (Z : Finset I) : (singles Z).map Subtype.val = Z.toList := by
  have p (i : I) : i ∈ Z.toList → i ∈ Z := fun h => mem_toList.mp h
  simpa only [singles,List.map_id_fun,id_eq] using (List.attachWith_map_val (f:=id) p)

def names (Z : Finset I) (l : List V) : List (Main Z V) :=
  (singles Z).map Sum.inl ++ (doubleList l).map Sum.inr

omit [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V] in
theorem names_nodup (Z : Finset I) (u : l.Nodup) : (names Z l).Nodup := by
  have b : (singles Z).Nodup := List.Nodup.of_map Subtype.val
    (by rw [singles_eq]; exact nodup_toList _)
  refine List.nodup_append.mpr ⟨b.map Sum.inl_injective,
    (nodup_double u).map Sum.inr_injective,?_⟩
  intro i p j q
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp p
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp q
  simp

omit [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V] in
theorem present (Z : Finset I) (h : ∀ i, i ∈ l) (i : Main Z V) : i ∈ names Z l := by
  rcases i with i|⟨i,b⟩
  · exact List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨i,(List.mem_attachWith _ _).mpr (mem_toList.mpr i.property),rfl⟩))
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(i,b),(mem_double _ _ _).mpr (h _),rfl⟩))

omit [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V] in
theorem mapped {A B D : Type} [AddCommGroup D] [Module F D]
    (f : A → B) (q : B → D) (x : List A) : word F q (x.map f) = word F (q ∘ f) x := by
  induction x with
  | nil => rfl
  | cons i x ih => rw [List.map_cons,word,word,ih]; rfl

omit [Fintype I] [Fintype V] in
theorem names_word (Z : Finset I) :
    word F (seats Z g m) (names Z l) =
      word F (inject ∘ axis F) Z.toList * word F (seat g m) (doubleList l) := by
  rw [names,word_append,mapped,mapped]
  conv_rhs => lhs; rw [← singles_eq Z,mapped]
  rfl

end

/-! For any prescribed set of fixed axes, regularity of the substituted root table is equivalent to nonvanishing after the full product is paired with these very axes. -/
section
variable {A : Form F (I → F)} {Z : Finset I}

omit [Fintype I] in
theorem prescribed (u : l.Nodup) (h : ∀ i, i ∈ l) :
    vac (A.C (fixedAxes F Z * product g m l)) ≠ 0 ↔
      Regular ((cross A).table (seats Z g m)) := by
  rw [← Form.paired _ _ (names_nodup Z u) (present Z h),names_word,
    fixedAxes,← private_root Z.toList u,Form.natural,vac_push,← Form.combine]
  rfl

variable {Q : H → FamilyOut F I} {S : Set H} {a : V → H}

end

end NR53.Wedge.Recover
