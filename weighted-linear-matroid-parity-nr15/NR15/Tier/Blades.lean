import NR15.Tier.Volume

/-!
Signs in the determinant identities are fixed by putting the two
columns of each pair consecutively. Pair order is immaterial since
degree-two elements commute, including in characteristic two.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset
variable {F V I K : Type} [Field F] [AddCommGroup V] [Module F V]

def legs (l : List I) := l.flatMap (fun i => [(i,false),(i,true)])

theorem legs_cons (i : I) (l : List I) :
    legs (i::l) = (i,false)::(i,true)::legs l := by simp [legs]

theorem legs_mem {l : List I} (i : I) (b : Bool) :
    (i,b) ∈ legs l ↔ i ∈ l := by
  cases b <;> simp [legs]

theorem legs_nodup {l : List I} (h : l.Nodup) : (legs l).Nodup := by
  induction l with
  | nil => simp [legs]
  | cons i l ih =>
    rw [List.nodup_cons] at h
    simp [legs_cons,legs_mem,h.1,ih h.2]

def pair (A : I × Bool → V) (i : I) : Ext F V := gen F (A (i,false)) * gen F (A (i,true))

theorem commute_gen (A : I × Bool → V) (i : I) (u : V) :
    pair A i * gen F u = gen F u * pair A i := by
  rw [pair,mul_assoc,gen_swap _ u,mul_neg,← mul_assoc,gen_swap _ u,
    neg_mul,neg_neg,mul_assoc]

theorem pair_commute (A : I × Bool → V) (i j : I) :
    pair (F := F) A i * pair A j = pair A j * pair A i := by
  change pair A i * (gen F _ * gen F _) = (gen F _ * gen F _) * pair A i
  rw [← mul_assoc,commute_gen,mul_assoc,commute_gen,mul_assoc]

theorem pair_gen (A : I × Bool → V) (i : I) (l : List I) :
    word F A (legs (i::l)) = pair A i * word F A (legs l) := by
  rw [legs_cons,word,word,pair,mul_assoc]

theorem pair_perm (A : I × Bool → V) {l r : List I} (p : l.Perm r) :
    word F A (legs l) = word F A (legs r) := by
  induction p with
  | nil => rfl
  | cons i q h => rw [pair_gen,pair_gen,h]
  | swap i j l => rw [pair_gen,pair_gen,pair_gen,pair_gen,← mul_assoc,← mul_assoc,
      pair_commute A j i]
  | trans _ _ g h => exact g.trans h

def blade (F : Type) [Field F] [Module F V] (A : I × Bool → V) (s : Finset I) :=
  word F A (legs s.toList)

theorem blade_empty (A : I × Bool → V) : blade F A ∅ = 1 := by
  simp [blade,legs,word]

theorem blade_insert [DecidableEq I] (A : I × Bool → V) {s : Finset I} {i : I} (n : i ∉ s) :
    blade F A (insert i s) = pair A i * blade F A s := by
  unfold blade
  rw [← pair_gen]
  apply pair_perm
  apply List.perm_ext_iff_of_nodup (nodup_toList _) (List.nodup_cons.mpr
    ⟨by simpa using n, nodup_toList _⟩) |>.mpr
  simp

theorem blade_kill (A : I × Bool → V) {s : Finset I} {i : I} (h : i ∈ s) (c : Bool) :
    gen F (A (i,c)) * blade F A s = 0 :=
  word_kill _ ((legs_mem _ _).mpr (mem_toList.mpr h))

theorem word_pull (A : I → V) (e : K → I) (l : List K) :
    word F (A ∘ e) l = word F A (l.map e) := by
  induction l with
  | nil => rfl
  | cons k l h => rw [List.map_cons,word,word,h]; rfl

def chosen (A : I × Bool → V) (s : Finset I) (k : ↥s × Bool) : V := A (k.1.val,k.2)

theorem blade_chosen (A : I × Bool → V) (s : Finset I) :
    blade F A s = word F (chosen A s) (legs s.attach.toList) := by
  have ht : s.toList.Perm (s.attach.toList.map Subtype.val) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _)
      ((nodup_toList _).map Subtype.val_injective)).mpr
    intro i
    simp
  have sub (v : List ↥s) :
      word F (chosen A s) (legs v) = word F A (legs (v.map Subtype.val)) := by
    induction v with
    | nil => rfl
    | cons i v h => rw [List.map_cons,pair_gen,pair_gen,h]; rfl
  rw [sub]
  exact pair_perm A ht

end NR15.Tier.Exterior
