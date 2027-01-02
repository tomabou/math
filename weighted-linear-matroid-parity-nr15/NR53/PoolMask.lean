import NR53.PoolNode
import NR53.FlagScan

/-! A support mask is produced by loops of single-cell reads. Every selected slot contributes its actual child mask. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Substitute
open Matrix Finset Skew Wedge Wedge.Recover
variable {F Y : Type} [Field F]
namespace Pool
variable {x : Pool F} {j N : ℕ} {z v : Mem F} {d : F}

section

abbrev IDs := Mem Bool
variable {n p : ℕ} {o : Results F IDs}

def chosen (p : ℕ) (u : IDs) : Finset (Fin p) :=
  univ.filter fun k => u k.val

def collect (p n : ℕ) (o : Results F IDs) : IDs :=
  tab false p (fun i => flagged n fun j => (o.1 j).2.2.2 i || (o.2 j).2.2.2 i)

@[simp] theorem chosen_iff {u : IDs} {i : Fin p} : i ∈ chosen p u ↔ u i.val = true :=
  by simp [chosen]

@[simp] theorem chosen_empty : chosen p (fun _ => false) = ∅ := by ext; simp

@[simp] theorem chosen_single (i : Fin p) :
    chosen p (store (fun _ => false) i.val true) = {i} := by
  ext j
  by_cases h : j = i
  · simp [h]
  · simp [store,show j.val ≠ i.val from fun e => h (Fin.ext e),h]

omit [Field F] in
theorem collected {i : Fin p} :
    i ∈ chosen p (collect p n o) ↔
      ∃ j : Fin n, i ∈ chosen p (o.1 j.val).2.2.2 ∨ i ∈ chosen p (o.2 j.val).2.2.2 := by
  rw [chosen_iff,collect,tab_in _ _ i.isLt,flagged_iff]
  simp only [Bool.or_eq_true,chosen_iff]
  exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,c⟩,fun ⟨j,c⟩ => ⟨_,j.isLt,c⟩⟩

variable [DecidableEq F] {J : Type*} {T : J → ℝ}

theorem paid_collect (p n : J → ℕ) (u : J → Results F IDs) (b : Budget T)
    (l : ∀ i, (p i:ℝ)*((n i:ℝ)+1) ≤ T i) :
    Paid F (fun i => (p i,n i,u i)) (fun i => collect (p i) (n i) (u i)) T := by
  let X := ℕ × ℕ × Results F IDs
  have h := Fixed.var (F:=F) (X:=X)
  have x := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ)
  have a := x.fst.fst.snd.snd
  have v := (a.fst.get x.snd).snd.snd.snd.get x.fst.snd
  have w := (a.snd.get x.snd).snd.snd.snd.get x.fst.snd
  exact h.fst.flags h.snd.fst (v.either w) _ b l

end

/-! The mask of all rows and columns is exactly the union of the child IDs. Inactive positions cannot add a bit. -/
section
variable {n p : ℕ} {o : Results F IDs}
variable [DecidableEq F] {r : Pool F} {E : Grid F} {g f : Child F IDs}

def noneChosen : IDs := fun _ => false

theorem active_of_id {b : Pick F (Bundle F IDs)}
    (h : Produced x noneChosen g j b) {i : ℕ} (u : b.2.2.2 i = true) :
    x.active j = true := by
  obtain ⟨z,_,rfl⟩ := h
  by_contra e
  rw [act,ite_eq_right e] at u
  exact Bool.false_ne_true u

namespace Meaning
variable {V K Z : Type} {M : Meaning F IDs V K Z} {e : Fin x.n ⊕ Fin x.n ≃ K}

def Placed (M : Meaning F IDs V K Z) (x r : Pool F) (e : Fin x.n ⊕ Fin x.n ≃ K) :=
  (∀ j : Fin x.n, x.active j.val → ∃ i, M.site i = e (.inl j)) ∧
  (∀ j : Fin x.n, r.active j.val → ∃ i, M.site i = e (.inr j))

def ids (M : Meaning F IDs V K Z) (e : Fin n ⊕ Fin n ≃ K) (u : Results F IDs)
    (p : ℕ) (i : V) := chosen p (M.returned e u i).2.2

theorem union_eq [Fintype V] (d : r.n = x.n) (a : M.Placed x r e)
    (s : Solved x r E noneChosen noneChosen g f o) (p : ℕ) :
    chosen p (collect p x.n o) = univ.biUnion (M.ids e o p) := by
  ext i
  rw [collected,mem_biUnion]
  constructor
  · rintro ⟨j,u|u⟩
    · obtain ⟨v,l⟩ := a.1 j (active_of_id (s.left _ j.isLt) (chosen_iff.mp u))
      refine ⟨v,mem_univ _,?_⟩
      rw [ids,returned,get,l,e.symm_apply_apply]
      exact u
    · obtain ⟨v,l⟩ := a.2 j (active_of_id (s.right _ (j.isLt.trans_eq d.symm)) (chosen_iff.mp u))
      refine ⟨v,mem_univ _,?_⟩
      rw [ids,returned,get,l,e.symm_apply_apply]
      exact u
  rintro ⟨v,_,k⟩
  rw [ids,returned,get] at k
  cases eq : e.symm (M.site v) with
  | inl j => exact ⟨j,.inl (by rw [eq] at k; exact k)⟩
  | inr j => exact ⟨j,.inr (by rw [eq] at k; exact k)⟩

end Meaning

end

end Pool

end NR53.Substitute
