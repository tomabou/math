import GMP.Reduction.Array.Lift
import GMP.Goal

/-!
# Converting between internal membership cells and the public bit mask

Both directions allocate and write the complete output. No reinterpretation
of an array or conversion of an entire selection is a primitive operation.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

def booleanStep (f : Flag) (i : ℕ) (a : Array Bool) :=
  Cost.bind (f i) (Cost.write a i)

def booleanTable (n : ℕ) (f : Flag) :=
  Cost.bind (alloc n false) fun a => loop n (booleanStep f) a

def exportBits (a : Array ℕ) :=
  Cost.bind (size a) fun n => booleanTable n (isMarked a)

def toIndex (a : Array Bool) (i : ℕ) :=
  branch (Cost.read a i false) (fun _ => ret 1) (fun _ => ret 0)

def importBits (a : Array Bool) :=
  Cost.bind (size a) fun n => ArrayCode.tabulate n (toIndex a)

section Syntax

variable {F E : Type} [Field F] [DecidableEq F]

theorem checkedBooleanStep {f : E → Flag} (hf : ReadFlag F f) :
    Checked F (fun z : ℕ × E × Array Bool =>
      keep z.2.1 (booleanStep (f z.2.1) z.1 z.2.2)) := by
  unfold booleanStep
  apply letKeep
  · exact .input (.pair (.fst (.snd .arg)) (.fst .arg)) hf
  exact .update .bit (.comp .fst .snd) (.fst (.fst .arg)) (.snd .arg)

theorem checkedBooleanTable {n : E → ℕ} {f : E → Flag}
    (hn : View F n) (hf : ReadFlag F f) :
    Checked F (fun e => keep e (booleanTable (n e) (f e))) := by
  have run := checkedLoop (body := fun i e => booleanStep (f e) i) hn
    (checkedBooleanStep hf)
  exact Checked.pipe (Checked.extend .bit hn (.lit .bit false)) run

theorem checkedExport : Checked F exportBits := by
  unfold exportBits
  apply letChecked
  · exact .size .arg
  have code := checkedBooleanTable (F := F) (n := fun z : Array ℕ × ℕ => z.2)
    (.snd .arg) (exprMarked.focus (.fst .arg))
  exact .output code .snd

theorem exprToIndex : ReadDigit F toIndex :=
  Expr.branch (.read .bit (.fst .arg) (.snd .arg) (.lit .bit false))
    (.value .index (.lit .index 1)) (.value .index (.lit .index 0))

theorem checkedImport : Checked F importBits := by
  unfold importBits
  apply letChecked
  · exact .size .arg
  have code := checkedTabulate (F := F) (n := fun z : Array Bool × ℕ => z.2)
    (exprToIndex.focus (.fst .arg)) (.snd .arg)
  exact .output code .snd

end Syntax

variable {n m c : ℕ}

theorem booleanTable_spec {f : Flag} (bound : ∀ i < n, (f i).2 ≤ c) :
    let z := booleanTable n f
    z.1.size = n ∧ (∀ i < n, z.1[i]? = some (f i).1) ∧ z.2 ≤ 3+n*(c+7) := by
  let P := fun i (a : Array Bool) => a.size = n ∧ ∀ j < i, a[j]? = some (f j).1
  have init : P 0 (Array.replicate n false) := ⟨Array.size_replicate,by simp⟩
  have step (i) (hi : i < n) a (ha : P i a) :
      P (i+1) (booleanStep f i a).1 ∧ (booleanStep f i a).2 ≤ c+2 := by
    simp only [booleanStep,Cost.bind,Cost.write]
    refine ⟨⟨Array.size_setIfInBounds.trans ha.1,?_⟩,by have := bound i hi; omega⟩
    intro j hj
    rw [Array.getElem?_setIfInBounds]
    by_cases eq : i = j
    · subst j
      simp [ha.1,hi]
    simp only [eq,ite_false]
    exact ha.2 j (by omega)
  obtain ⟨ok,cost⟩ := loop_bound P init step
  refine ⟨ok.1,ok.2,?_⟩
  simp only [booleanTable,Cost.bind,alloc]
  rw [show c+7 = c+2+2+3 by omega,Nat.mul_add n (c+2+2)]
  omega

theorem export_spec {J : Finset (Fin m)} {a : Array ℕ} (h : Represents J a) :
    (exportBits a).1 = GMP.mask J ∧ (exportBits a).2 ≤ 5+10*m := by
  obtain ⟨sz,entry,cost⟩ := booleanTable_spec (n := m) (f := isMarked a)
    (c := 3) (fun _ _ => le_rfl)
  simp only [exportBits,Cost.bind,size,h.size]
  refine ⟨?_,by omega⟩
  apply Array.ext_getElem?
  intro i
  by_cases hi : i < m
  · rw [entry i hi,Array.getElem?_eq_getElem (by simpa)]
    have yes := marked_iff h ⟨i,hi⟩
    change (isMarked a i).1 = true ↔ _ at yes
    simp [GMP.mask,← yes]
  rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by simp; omega)]

theorem import_spec {a : Array Bool} (h : a.size = m) :
    Represents (GMP.decode m a) (importBits a).1 ∧ (importBits a).2 ≤ 5+9*m := by
  have c (i) (_ : i < m) : (toIndex a i).2 ≤ 2 := by
    unfold toIndex branch
    cases (Cost.read a i false).1 <;> exact le_rfl
  obtain ⟨sz,entry,cost⟩ := tabulate_spec m (toIndex a) c
  simp only [importBits,Cost.bind,size,h]
  refine ⟨represents_of_mem sz ?_,by omega⟩
  intro p
  rw [entry p.val p.isLt,GMP.mem_decode]
  have eq (b : Bool) :
      (branch (b,1) (fun _ => ret (1 : ℕ)) (fun _ => ret 0)).1 = 1 ↔ b = true := by
    cases b <;> decide
  exact eq (a[p.val]?.getD false)

end GMP.Reduction.ArrayCode
