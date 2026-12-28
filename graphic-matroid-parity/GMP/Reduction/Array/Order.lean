import GMP.Reduction.Array.CheckInput
import GMP.Reduction.Array.Tabulate

/-!
# The four-pass ordering routine in checked scalar pseudocode

The output lists every input label once in increasing key order,
with the original label used as tie break. An adjacent test in a later
loop handles invalid pairs and duplicates, so the array length here
is exactly the input pair count, including unusable labels.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

def numPairs (a : Array ℕ) : Run ℕ :=
  Cost.bind (size a) fun top => Cost.div top 4

def identityArray (a : Array ℕ) : Run (Array ℕ) :=
  Cost.bind (numPairs a) fun m => tabulate m ret

def reorder (f : Pair → ℕ) (x : Input) (xs : Array ℕ) : Run (Array ℕ) :=
  pass (digit f x.2) xs x.1

def four {E T : Type} (start : E → Run T) (p q r s : E → T → Run T) (x : E) : Run T :=
  Cost.bind (start x) fun a =>
  Cost.bind (p x a) fun b =>
  Cost.bind (q x b) fun c =>
  Cost.bind (r x c) fun d =>
  s x d

def order : Input → Run (Array ℕ) :=
  four (fun x => identityArray x.2) (reorder (·.2.2)) (reorder (·.2.1))
    (reorder (·.1.2)) (reorder (·.1.1))

section Syntax

variable {F E T : Type} [Field F] [DecidableEq F]

theorem exprNumPairs : Expr F numPairs :=
  letExpr (q := fun _ top => Cost.div top 4) (.size .arg)
    (.idx .div (.snd .arg) (.lit .index 4))

theorem checkedIdentity {a : E → Array ℕ} (h : View F a) :
    Checked F (fun x => keep x (identityArray (a x))) := by
  unfold identityArray
  apply letKeep
  · exact .input h exprNumPairs
  have hd : ReadDigit F (fun _ : E × ℕ => ret) := Expr.value .index (.snd .arg)
  have out := checkedTabulate hd (.snd .arg)
  exact Checked.output out (.split .fst .arg)

theorem checkedReorder {f : Pair → ℕ} (h : View F f) :
    Checked F (fun z : Input × Array ℕ => keep z.1 (reorder f z.1 z.2)) := by
  have hd : ReadDigit F (fun z : Input × Array ℕ => digit f z.1.2) :=
    (exprDigit h).focus (.snd (.fst .arg))
  have work := checkedPass hd (.snd .arg) (.fst (.fst .arg))
  exact Checked.output work (.split .fst .arg)

theorem checkedFour {start : E → Run T} {p q r s : E → T → Run T}
    (h : Checked F (fun x => keep x (start x)))
    (a : Checked F (fun z : E × T => keep z.1 (p z.1 z.2)))
    (b : Checked F (fun z : E × T => keep z.1 (q z.1 z.2)))
    (c : Checked F (fun z : E × T => keep z.1 (r z.1 z.2)))
    (d : Checked F (fun z : E × T => keep z.1 (s z.1 z.2))) :
    Checked F (fun x => keep x (four start p q r s x)) :=
  .pipe h (.pipe a (.pipe b (.pipe c d)))

theorem checkedOrder : Checked F (fun x => keep x (order x)) :=
  checkedFour (start := fun x : Input => identityArray x.2)
    (p := reorder (·.2.2)) (q := reorder (·.2.1))
    (r := reorder (·.1.2)) (s := reorder (·.1.1))
    (checkedIdentity (.snd .arg)) (checkedReorder (.snd (.snd .arg)))
    (checkedReorder (.fst (.snd .arg))) (checkedReorder (.snd (.fst .arg)))
    (checkedReorder (.fst (.fst .arg)))

end Syntax

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem numPairs_encode : numPairs (encode G).2 = (m,3) := by
  simp only [numPairs,Cost.bind,Cost.div,size,encode_size,Prod.mk.injEq]
  exact ⟨by omega,trivial⟩

theorem identity_spec :
    (identityArray (encode G).2).1.toList = (List.finRange m).map Fin.val ∧
    (identityArray (encode G).2).2 ≤ 7 + 7*m := by
  have eq (i) (hi : i < m) : (List.range m)[i]? = some (ret i).1 := by simp [ret,hi]
  obtain ⟨same,cost⟩ := tabulate_list ret (List.length_range (n := m)) eq (c := 0)
    (fun _ _ => le_rfl)
  rw [identityArray,numPairs_encode,range_map]
  exact ⟨same,by simp only [Cost.bind]; omega⟩

theorem reorder_spec (f : Pair → ℕ) (g : Fin m → Fin n)
    (h : ∀ p, f (pairIndex (G.key p)) = (g p).val)
    {xs : Array ℕ} {ps : List (Fin m)} (hs : xs.toList = ps.map Fin.val) :
    (reorder f (encode G) xs).1.toList = (Radix.pass g ps).val.map Fin.val ∧
    (reorder f (encode G) xs).2 ≤ 15 + 11*n + ps.length*86 :=
  (digit_realizes G f g h).sort hs

private theorem four_eq {E T : Type} (start : E → Run T) (p q r s : E → T → Run T) (x : E) :
    let a := start x
    let b := p x a.1
    let c := q x b.1
    let d := r x c.1
    let e := s x d.1
    four start p q r s x = (e.1,a.2+(b.2+(c.2+(d.2+e.2+1)+1)+1)+1) := rfl

private theorem sum_cost {a b c d e : ℕ}
    (ha : a ≤ 7 + 7*m) (hb : b ≤ 15 + 11*n + m*86) (hc : c ≤ 15 + 11*n + m*86)
    (hd : d ≤ 15 + 11*n + m*86) (he : e ≤ 15 + 11*n + m*86) :
    a+(b+(c+(d+e+1)+1)+1)+1 ≤ 71+44*n+351*m := by omega

/-- Explicit primitive-operation bound, valid also for empty input. -/
theorem order_spec :
    (order (encode G)).1.toList = (Reduction.sort G (List.finRange m)).val.map Fin.val ∧
    (order (encode G)).2 ≤ 71+44*n+351*m := by
  obtain ⟨seed,cost₀⟩ := identity_spec G
  obtain ⟨w,cost₁⟩ := reorder_spec G (·.2.2) (fun p => (G.key p).2.2) (fun _ => rfl) seed
  obtain ⟨x,cost₂⟩ := reorder_spec G (·.2.1) (fun p => (G.key p).2.1) (fun _ => rfl) w
  obtain ⟨y,cost₃⟩ := reorder_spec G (·.1.2) (fun p => (G.key p).1.2) (fun _ => rfl) x
  obtain ⟨z,cost₄⟩ := reorder_spec G (·.1.1) (fun p => (G.key p).1.1) (fun _ => rfl) y
  rw [order,four_eq]
  dsimp only [Reduction.sort]
  refine ⟨z,?_⟩
  have len (g : Fin m → Fin n) (l) := (Radix.pass_perm g l).length_eq
  simp only [len,List.length_finRange] at cost₁ cost₂ cost₃ cost₄
  exact sum_cost cost₀ cost₁ cost₂ cost₃ cost₄

end GMP.Reduction.ArrayCode
