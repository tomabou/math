import FastLDMI.Window.Work.Read

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}

/-! # Earliest successful price-class query including the source -/

def ListedAt (l : List V) : Option V → Prop
  | none => True
  | some i => i ∈ l

def First (rank : Option V → ℕ) (T : Option V → Prop) (l : List V) :
    Option (Option V) → Prop
  | none => ∀ a, ListedAt l a → ¬T a
  | some a => ListedAt l a ∧ T a ∧ ∀ b, ListedAt l b → T b → rank a ≤ rank b

def findOn (f : Option V → Result Bool) : List V → Result (Option (Option V))
  | [] =>
    let t := f none
    ⟨if t.value then some none else none,t.cost+steps [
      .read,.jump,.read,.write,.jump,.read,.jump,.write,.write]⟩
  | i::l =>
    let r := findOn f l
    let t := f (some i)
    ⟨if r.value.isSome then r.value else if t.value then some (some i) else none,
      r.cost+t.cost+steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.write,
        .jump,.read,.jump,.read,.jump,.read,.write,.write]⟩

omit [Fintype V] [DecidableEq V] in
theorem head_or (i : V) (l : List V) (a : Option V) :
    ListedAt (i::l) a ↔ a = some i ∨ ListedAt l a := by cases a <;> simp [ListedAt]

omit [Fintype V] [DecidableEq V] in
theorem findOn_ok {f : Option V → Result Bool} {T : Option V → Prop}
    {rank : Option V → ℕ} (u : ∀ i ∈ l, rank none ≤ rank (some i))
    (w : l.Pairwise (fun i j => rank (some j) ≤ rank (some i)))
    (h : ∀ a, ListedAt l a → ((f a).value = true ↔ T a))
    (p : ∀ a, (f a).cost ≤ κ) :
    First rank T l (findOn f l).value ∧ (findOn f l).cost ≤ (18+κ)*(l.length+1) := by
  induction l with
  | nil =>
    have g := p none
    have e := h none trivial
    simp only [findOn,steps,List.length_cons,List.length_nil]
    constructor
    · split
      · exact ⟨trivial,e.mp (by assumption),by rintro (_|i) t; exact fun _ => le_rfl; cases t⟩
      rintro (_|i) t
      · exact mt e.mpr (by assumption)
      cases t
    omega
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp w
    obtain ⟨v,t⟩ := ih (fun _ m => u _ (List.mem_cons_of_mem _ m)) b
      (fun j r => h j ((head_or ..).mpr (Or.inr r)))
    have e := h _ ((head_or ..).mpr (Or.inl (rfl : some i = _)))
    have c := p (some i)
    simp only [findOn,steps,List.length_cons,List.length_nil]
    constructor
    · cases q : (findOn f l).value with
      | none =>
        rw [q] at v
        simp only [Option.isSome_none,Bool.false_eq_true,if_false]
        split
        · refine ⟨List.mem_cons_self,e.mp (by assumption),?_⟩
          intro j r z
          rw [(head_or ..).mp r |>.resolve_right (fun m => v _ m z)]
        intro j r
        rcases (head_or ..).mp r with rfl|g
        · exact mt e.mpr (by assumption)
        exact v _ g
      | some j =>
        rw [q] at v
        simp only [Option.isSome_some,if_true]
        refine ⟨(head_or ..).mpr (Or.inr v.1),v.2.1,?_⟩
        intro k r z
        rcases (head_or ..).mp r with rfl|g
        · cases j
          · exact u _ List.mem_cons_self
          exact a _ v.1
        exact v.2.2 _ g z
    rw [mul_add _ (_+1),mul_one]
    omega

end
end FastLDMI.Gliding
