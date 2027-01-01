import FastLDMI.TS2.Fetch.Cached

/-!
A physical refinement of TS2.Fetch.Gather. Each row produced by Collect
is retained as a handle at its position. The blank store has no valid
addresses. A write installs a single handle. The theorem lookup_exact
identifies Fetch.lookup, including its cost, with a single cell query.
-/
namespace FastLDMI.Audit.Cache
open Arms Arms.Dag Arms.TF TS2 TS2.Fetch
variable {V K : Type} {n : ℕ}

abbrev Store (V : Type) := ℕ → Option (List V)

inductive Fill (U : List (Entry V K)) :
    ℕ → List (Key n) → Store V → ℕ → Prop
  | nil {j} : Fill U j [] (fun _ => none) (steps [.read,.jump,.write])
  | cons {j i a d q b A t} :
      Collect (insert i a) 0 U q b →
      Fill U (j+1) d A t →
      Fill U j ((i,a)::d) (Function.update A j (some q))
        (steps [.read,.jump,.read,.read,.read,.read,.read,.write,.jump,.read,
          .jump,.read,.write,.write,.write] + b + t)

def Stores (j : ℕ) (A : Store V) (D : List (List V)) :=
  ∀ i, A (j+i) = D[i]?

variable {U : List (Entry V K)} {d : List (Key n)} {D : List (List V)} {k : ℕ}

theorem fill (p : Gather U d D k) (j : ℕ) :
    ∃ A, Fill U j d A k ∧ Stores j A D := by
  induction p generalizing j with
  | nil => exact ⟨_,.nil,fun _ => by simp⟩
  | cons q _ ih =>
    obtain ⟨A,f,s⟩ := ih (j+1)
    refine ⟨_,.cons q f,?_⟩
    rintro (_|i)
    · simp
    rw [Function.update_of_ne (by omega),show j+(i+1) = j+1+i by omega,s]
    rfl

def read (A : Store V) (i : ℕ) (q : List V) (t : ℕ) :=
  A i = some q ∧ t = steps [.read,.read,.jump,.read,.write]

theorem lookup_exact {A : Store V} (v : Stores 0 A D) :
    read A = Fetch.lookup D := by
  funext i q t
  apply propext
  have h : A i = D[i]? := by simpa using v i
  simp only [read,h,Fetch.lookup,List.getElem?_eq_some_iff,List.get_eq_getElem]
  constructor
  · rintro ⟨⟨e,a⟩,b⟩
    exact ⟨e,a.symm,b⟩
  rintro ⟨e,a,b⟩
  exact ⟨⟨e,a.symm⟩,b⟩

theorem cached (p : Gather U d D k) :
    ∃ A, Fill U 0 d A k ∧ read A = Fetch.lookup D := by
  obtain ⟨A,v,s⟩ := fill p 0
  exact ⟨A,v,lookup_exact s⟩

end FastLDMI.Audit.Cache
