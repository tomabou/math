import FastLDMI.Audit.Sites.Retrieve
import FastLDMI.Audit.Sites.Answer

/-!
The many-source decoder has two additional traversals. Search the
source prefix for the first selected index and write the physical
selection mask in a second loop. The set of this mask is only its
denotation.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Lane

variable {A : Type} [LinearOrder A]

def findSource (S : Finset (Idx A (Fin n))) : List A → Measured (Option A)
  | [] => ⟨none,steps [.read,.jump,.write]⟩
  | i::l =>
    let y := findSource S l
    ⟨if src i ∈ S then some i else y.result,
      y.time+steps [.read,.read,.jump,.read,.jump,.write,.write]⟩

theorem findSource_exact (S : Finset (Idx A (Fin n))) (l : List A) :
    findSource S l = ⟨l.find? (fun i => decide (src i ∈ S)),3+l.length*7⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [findSource,ih]
    by_cases h : src i ∈ S <;> simp [h,steps,Nat.add_mul,Nat.add_assoc]

def physicalHits (S : Finset (Idx A (Fin n))) :=
  bitTable n (fun i => ⟨decide (pos i ∈ S),steps [.read,.read,.jump]⟩)

def reach (axis : Axis A) (S : Finset (Idx A (Fin n))) :
    Measured (Option A × Finset (Fin n)) :=
  let p := findSource S axis.indices
  let b := physicalHits S
  ⟨(p.result,univ.filter (fun i => b.result i)),p.time+b.time+steps [.write,.write]⟩

theorem reach_exact (axis : Axis A) (S : Finset (Idx A (Fin n))) :
    reach axis S = Gather.locate axis S := by
  simp only [reach,physicalHits,findSource_exact,bitTable_exact,Gather.locate,decide_eq_true_eq,
    steps,List.length_cons,List.length_nil,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,Axis.len]
  apply congrArg₂ Measured.mk rfl
  omega

variable [DecidableEq K] {U : List (TF.Entry V K)} {O : Order (Fin n)} {C : Board (Fin n) K}
    {J : List (Dag.Label (Fin n) K)} {q : List V}

inductive Lookup (U : List (TF.Entry V K)) (O : Order (Fin n))
    (C : Board (Fin n) K) (J : List (Dag.Label (Fin n) K)) :
    ℕ → List V → ℕ → Prop
  | run {i l W w b q t} :
      l = seekList i J → l.result = some W →
      Recover O C W w b →
      Children (insert W.1.2 w) 0 U q t →
      Lookup U O C J i q
        (l.time+steps [.read,.jump,.read,.read,.jump,.read,.read,.read,.write,.jump]+b+t)

omit [DecidableEq V] in
theorem lookup_iff : Lookup U O C J k q m ↔ TF.Retrieve U O C J k q m := by
  constructor
  · intro z
    cases z with
    | run e a b c =>
      subst_vars
      obtain ⟨i,rfl,rfl⟩ := seekList_at.mp a
      rw [seekList_exact]
      exact .atIndex b (children_iff.mp c)
  intro z
  cases z with
  | @atIndex i w b q t p r =>
    have y := Lookup.run (U:=U) (O:=O) (C:=C) (J:=J) rfl
      (seekList_at.mpr ⟨i,rfl,rfl⟩) p (children_iff.mpr r)
    rw [seekList_exact] at y
    exact y

end FastLDMI.Audit.Sites
