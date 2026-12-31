import Rank2.Forest.BfsDecode
import Rank2.Forest.Forecast

/-! A single scatter, with a slot for each receiving component.
Each eligible item writes its own small directory number, so the
last successful write in a group supplies an explicit witness. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace GroupWrite

variable {I J K : Type} {A : Wire} {m : ℕ}

def Found (owner : I → J) (ok : I → Prop) (j : J) : Option I → Prop
  | none => ∀ i, owner i = j → ¬ok i
  | some i => owner i = j ∧ ok i

def scatter [DecidableEq J] (owner : I → J) (ok : I → Prop) [DecidablePred ok]
    (i : I) (old : J → Option I) : J → Option I :=
  if ok i then Function.update old (owner i) (some i) else old

def winners [DecidableEq J] (owner : I → J) (ok : I → Prop) [DecidablePred ok]
    (l : List I) : J → Option I :=
  l.foldr (scatter owner ok) (fun _ => none)

theorem found [DecidableEq J] (owner : I → J) (ok : I → Prop) [DecidablePred ok]
    (l : List I) (j : J) :
    Found owner (fun i => i ∈ l ∧ ok i) j (winners owner ok l j) := by
  induction l with
  | nil => simp [winners,Found]
  | cons i l ih =>
    have hm : Found owner (fun t => t ∈ i::l ∧ ok t) j (winners owner ok l j) ∨
        (owner i = j ∧ ok i) := by
      cases h : winners owner ok l j <;> rw [h,Found] at ih
      · by_cases he : owner i = j ∧ ok i
        · exact .inr he
        left
        rintro t ht ⟨hm,ho⟩
        rcases List.mem_cons.mp hm with rfl|ht'
        · exact he ⟨ht,ho⟩
        exact ih t ht ⟨ht',ho⟩
      · exact .inl ⟨ih.1,List.mem_cons_of_mem _ ih.2.1,ih.2.2⟩
    rw [show winners owner ok (i::l) = scatter owner ok i (winners owner ok l) from rfl]
    by_cases ho : ok i
    · rw [scatter,ite_eq_left ho]
      by_cases he : j = owner i
      · rw [he,Function.update_self]
        exact ⟨rfl,List.mem_cons_self,ho⟩
      rw [Function.update_of_ne he]
      exact hm.resolve_right (fun h => he h.1.symm)
    rw [scatter,ite_eq_right ho]
    exact hm.resolve_right (fun h => ho h.2)

variable [Fintype I]

def encode (v : Option I) := (Fintype.equivFin (Option I) v).val

def decode (t : ℕ) : Option I :=
  if h : t < Fintype.card (Option I) then (Fintype.equivFin (Option I)).symm ⟨t,h⟩
  else none

theorem inverse (v : Option I) : decode (encode v) = v := by
  rw [encode,decode,dite_eq_left (Fin.isLt _),Fin.eta]
  exact Equiv.symm_apply_apply _ _

theorem fits (hi : Fintype.card I ≤ m) (v : Option I) : encode v < width m := by
  have hn : encode v < Fintype.card (Option I) := Fin.isLt _
  rw [Fintype.card_option] at hn
  unfold width
  omega

abbrev Directory (J : Type) := Table J Index

def codes (w : J → Option I) := fun j => encode (w j)

variable [Fintype J] [DecidableEq J]

def assign (r : I → Code A (Addr J)) (q : I → Code A Flag) (i : I) :
    Code (Both A (Directory J)) (Directory J) :=
  .cond (.seq .fst (q i))
    (.write .snd (.seq .fst (r i)) (.number (encode (some i)))) .snd

def applyAll (r : I → Code A (Addr J)) (q : I → Code A Flag) :
    List I → Code A (Directory J)
  | [] => .tab fun _ => .number (encode (I:=I) none)
  | i::l => .keep (applyAll r q l) (assign r q i)

end GroupWrite
end Rank2.Forest
