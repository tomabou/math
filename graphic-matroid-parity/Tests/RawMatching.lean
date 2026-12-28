import GMP.Reduction.Array.Build
import GMP.Goal

/-!
# Matching as graphic matroid parity

The input to matching has two endpoint slots per label. Give each vertex
two copies, and replace each endpoint occurrence by an edge between its
copies. The transformed graph has 2n vertices and m *pairs*, in the same
label order as the matching input. Parallel input edges and isolated
vertices are allowed. Matching means no endpoint occurs twice, which
also excludes selecting a loop.

The transformation and its composition with a supplied solver use the
checked fixed-record language. The theorem `reduction` charges all four
written slots per original matching edge and uses the original mask.
-/

namespace GMP.RawMatching

open Cost Reduction.ArrayCode

variable {n m : ℕ} (H : Fin m × Bool → Fin n)

/-- No two selected endpoint slots can contain the same vertex. -/
def Matching (J : Finset (Fin m)) : Prop :=
  Set.InjOn H (Instance.positions J)

private def left (v : Fin n) : Fin (2*n) := ⟨v.val,by omega⟩
private def right (v : Fin n) : Fin (2*n) := ⟨v.val+n,by omega⟩

def graph : Instance (Fin (2*n)) (Fin m) :=
  ⟨fun e => (left (H e),right (H e))⟩

theorem matching_iff (J : Finset (Fin m)) : Matching H J ↔ (graph H).Feasible J := by
  constructor
  · intro h T sub nonempty
    obtain ⟨e,he⟩ := nonempty
    refine ⟨left (H e),?_⟩
    have one (f) (hf : f ∈ T) :
        (graph H).endsAt f (left (H e)) = if f = e then 1 else 0 := by
      have dis : right (H f) ≠ left (H e) := by
        intro eq
        have := congrArg Fin.val eq
        simp only [right,left] at this
        omega
      have same : left (H f) = left (H e) ↔ f = e := by
        refine ⟨?_,?_⟩
        · intro eq
          apply h (sub hf) (sub he)
          exact Fin.ext (congrArg (fun t : Fin (2*n) => t.val) eq)
        rintro rfl
        rfl
      simp only [Instance.endsAt,graph,dis,ite_false,Nat.add_zero,same]
    rw [Instance.degree,Finset.sum_congr rfl one]
    simp [he]
  intro h e he f hf eq
  apply ((graph H).independent_of_forest h).injOn he hf
  funext v
  simp only [Instance.incidence,Instance.endsAt,graph,eq]
  rfl

/-- The original indices also give the matching answer. -/
theorem optimum (J : Finset (Fin m)) : (graph H).Maximum J ↔
    Matching H J ∧ ∀ K, Matching H K → K.card ≤ J.card := by
  simp only [Instance.Maximum,matching_iff]

/-- Input order is endpoint 0 then endpoint 1 at each original label. -/
def input : GMP.Input :=
  (n,Array.ofFn fun i : Fin (2*m) =>
    (H (⟨i.val/2,by omega⟩,decide (i.val%2=1))).val)

def slot (x : GMP.Input) (i : ℕ) : Run ℕ :=
  Cost.bind (Cost.div i 2) fun j =>
  Cost.bind (Cost.read x.2 j 0) fun v =>
  Cost.bind (Cost.mod i 2) fun side =>
  Cost.bind (Cost.mul side x.1) fun offset =>
  Cost.add v offset

def expand (x : GMP.Input) : Run GMP.Input :=
  Cost.bind (size x.2) fun k =>
  Cost.bind (Cost.mul 2 k) fun len =>
  Cost.bind (Cost.mul 2 x.1) fun vertices =>
  Cost.bind (tabulate len (slot x)) fun a =>
  ret (vertices,a)

private theorem digit : ReadDigit (ZMod 2) slot := by
  unfold ReadDigit slot
  apply letExpr
  · exact .idx .div (.snd .arg) (.lit .index 2)
  apply letExpr
  · exact .read .index (.snd (.fst (.fst .arg))) (.snd .arg) (.lit .index 0)
  apply letExpr
  · exact .idx .mod (.snd (.fst (.fst .arg))) (.lit .index 2)
  apply letExpr
  · exact .idx .mul (.snd .arg) (.fst (.fst (.fst (.fst (.fst .arg)))))
  exact .idx .add (.snd (.fst (.fst .arg))) (.snd .arg)

theorem checked : Checked (ZMod 2) expand := by
  unfold expand
  apply letChecked
  · exact .size (.snd .arg)
  apply letChecked
  · exact .idx .mul (.lit .index 2) (.snd .arg)
  apply letChecked
  · exact .idx .mul (.lit .index 2) (.fst (.fst (.fst .arg)))
  have src : View (ZMod 2) (fun x : ((GMP.Input × ℕ) × ℕ) × ℕ => x.1.1.1) :=
    .fst (.fst (.fst .arg))
  have t := checkedTabulate (n := fun x : ((GMP.Input × ℕ) × ℕ) × ℕ => x.1.2)
    (digit.focus src) (.snd (.fst .arg))
  have out : Move (ZMod 2) (fun z : (((GMP.Input × ℕ) × ℕ) × ℕ) × Array ℕ =>
      (z.1.2,z.2)) := .split .snd .arg
  exact Checked.pipe t (.value out)

private theorem slot_eq (i : ℕ) (hi : i < 4*m) :
    (slot (input H) i).1 =
      atSlot (raw (graph H) ⟨i/4,by omega⟩) (i%4) := by
  have rd (a : Array ℕ) (j : ℕ) : Cost.read a j 0 = (load a j,1) := rfl
  simp only [slot,Cost.bind,Cost.div,Cost.mod,rd,Cost.mul,Cost.add]
  have len : (input H).2.size = 2*m := by simp [input]
  rw [load_eq (by omega)]
  simp only [input,Array.getElem_ofFn]
  have eq : (⟨i/2/2,by omega⟩ : Fin m) = ⟨i/4,by omega⟩ := Fin.ext (by dsimp; omega)
  rw [eq]
  have r : i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 := by omega
  have a : i/2%2 = i%4/2 := by omega
  have b : i%2 = i%4%2 := by omega
  rw [a,b]
  rcases r with e|e|e|e <;> simp [atSlot,raw,pairIndex,edgeIndex,graph,left,right,e]

theorem built :
    (expand (input H)).1 = GMP.encode (graph H) ∧
    (expand (input H)).2 ≤ 10+64*m := by
  have len : (input H).2.size = 2*m := by simp [input]
  obtain ⟨sz,entry,price⟩ := tabulate_spec (4*m) (slot (input H)) (c := 9)
    (fun _ _ => le_rfl)
  have table : (tabulate (4*m) (slot (input H))).1 = (GMP.encode (graph H)).2 := by
    apply Reduction.ArrayCode.ext (sz.trans (encode_size _).symm)
    intro i hi
    rw [sz] at hi
    rw [entry i hi,slot_eq H i hi,load_eq (by rw [encode_size]; exact hi)]
    simp only [Reduction.ArrayCode.encode,Array.getElem_ofFn]
  simp only [expand,Cost.bind,size,len,Cost.mul,show 2*(2*m) = 4*m by omega,ret,table]
  exact ⟨rfl,by omega⟩

def solver (p : GMP.Solver) : GMP.Solver where
  run x := Cost.bind (expand x) p.run
  checked := .pipe checked p.checked

/-- For example specialize this reduction to any solver supplied by
`GMP.checked`. The dimensions in the charge precede simplification. -/
theorem reduction (p : GMP.Solver) (ok : GMP.Solves p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m : ℕ) (H : Fin m × Bool → Fin n),
      let z := (solver p).run (input H)
      z.1.size = m ∧ Matching H (decode m z.1) ∧
        (∀ K, Matching H K → K.card ≤ (decode m z.1).card) ∧
        (z.2 : ℝ) ≤ C * allowance (2*n) m + 11 + 64*m := by
  obtain ⟨C,pos,sound⟩ := (solves_iff p).mp ok
  refine ⟨C,pos,?_⟩
  intro n m H
  obtain ⟨x,fee⟩ := built H
  obtain ⟨sz,best,bound⟩ := sound _ _ (graph H)
  obtain ⟨good,high⟩ := (optimum H _).mp best
  simp only [solver,Cost.bind,x]
  refine ⟨sz,good,high,?_⟩
  have e : ((expand (input H)).2 : ℝ) ≤ 10+64*m := by exact_mod_cast fee
  push_cast
  linarith only [e,bound]

#print axioms reduction

end GMP.RawMatching
