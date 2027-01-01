import TinyProgress

/-!
# Constant-length probes for the uniform active solver

A probe is an ordered tuple of three or five entries. Each entry is
padding or a block together with an index in the small grid. All lists
constructed by decoding these tuples have length at most five. A lookup
in a probe never traverses the full set of blocks.
-/
open RankTwo.Interaction Fintype
set_option autoImplicit false
namespace SymbolicRank.Uniform
namespace ShortProbe

abbrev Pair (I : Type) := I × Fin 42
abbrev Piece (I : Type) := Fin 1 ⊕ Pair I
abbrev Three (I : Type) := Piece I × Piece I × Piece I
abbrev Five (I : Type) := Piece I × Piece I × Three I
abbrev Directed (I : Type) := I × I × Three I

variable {I α F : Type}

def prepend : Piece I → List (Pair I) → List (Pair I)
  | .inl _, l => l
  | .inr h, l => h :: l

def triple (u : Three I) := prepend u.1 (prepend u.2.1 (prepend u.2.2 []))
def quint (u : Five I) := prepend u.1 (prepend u.2.1 (triple u.2.2))
def nodes (l : List (Pair I)) := l.map Prod.fst

theorem prepend_length (h : Piece I) (l : List (Pair I)) :
    (prepend h l).length ≤ l.length + 1 := by
  cases h <;> simp [prepend]

theorem triple_length (u : Three I) : (nodes (triple u)).length ≤ 3 := by
  rw [nodes,List.length_map,triple]
  have a := prepend_length u.1 (prepend u.2.1 (prepend u.2.2 []))
  have b := prepend_length u.2.1 (prepend u.2.2 [])
  have c := prepend_length u.2.2 []
  simp only [List.length_nil] at c
  omega

theorem quint_length (u : Five I) : (nodes (quint u)).length ≤ 5 := by
  rw [nodes,List.length_map,quint]
  have a := prepend_length u.1 (prepend u.2.1 (triple u.2.2))
  have b := prepend_length u.2.1 (triple u.2.2)
  have c := triple_length u.2.2
  rw [nodes,List.length_map] at c
  omega

theorem triple_onto (l : List (Pair I)) (h : l.length ≤ 3) : ∃ u, triple u = l := by
  rcases l with _|⟨a,l⟩
  · exact ⟨(.inl 0,.inl 0,.inl 0),rfl⟩
  rcases l with _|⟨b,l⟩
  · exact ⟨(.inr a,.inl 0,.inl 0),rfl⟩
  rcases l with _|⟨c,l⟩
  · exact ⟨(.inr a,.inr b,.inl 0),rfl⟩
  rcases l with _|⟨d,l⟩
  · exact ⟨(.inr a,.inr b,.inr c),rfl⟩
  · simp only [List.length_cons] at h; omega

theorem quint_onto (l : List (Pair I)) (h : l.length ≤ 5) : ∃ u, quint u = l := by
  rcases l with _|⟨a,l⟩
  · exact ⟨(.inl 0,.inl 0,.inl 0,.inl 0,.inl 0),rfl⟩
  rcases l with _|⟨b,l⟩
  · exact ⟨(.inr a,.inl 0,.inl 0,.inl 0,.inl 0),rfl⟩
  obtain ⟨c,ec⟩ := triple_onto l (by simp only [List.length_cons] at h; omega)
  exact ⟨(.inr a,.inr b,c),congrArg (fun w => a :: b :: w) ec⟩

variable [DecidableEq I]

/-- Read a short sparse vector, with the supplied zero off its support. -/
def pick (zero : α) (g : Fin 42 → α) (i : I) : List (Pair I) → α
  | [] => zero
  | (j,t)::l => if i = j then g t else pick zero g i l

def vector (zero : α) (g : Fin 42 → α) (l : List (Pair I)) : I → α :=
  fun i => pick zero g i l

variable [Field F]

theorem on (g : Fin 42 → F) (l : List (Pair I)) :
    On (support (nodes l)) (vector 0 g l) := by
  intro i hi
  unfold vector
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨j,t⟩
    simp only [support,nodes,List.map_cons,List.mem_cons,not_or] at hi
    rw [pick,if_neg hi.1]
    exact ih hi.2

theorem realize {g : Fin 42 → F} (ig : Function.Injective g)
    {W : List I} {x : I → F}
    (gx : GridPoint (Finset.univ.map ⟨g,ig⟩) (support W) x) :
    ∃ l : List (Pair I), nodes l = W ∧ vector 0 g l = x := by
  have mem (i : I) : ∃ t, i ∈ W → g t = x i := by
    by_cases hi : i ∈ W
    · obtain ⟨t,_,e⟩ := Finset.mem_map.mp (gx.2 i hi)
      exact ⟨t,fun _ => e⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose a ha using mem
  let add := fun i => (i,a i)
  have entry (w : List I) (i : I) :
      pick 0 g i (w.map add) = if i ∈ w then g (a i) else 0 := by
    induction w with
    | nil => simp [pick]
    | cons j w ih =>
      by_cases eq : i = j
      · subst j
        simp [pick,add]
      · simp only [List.map_cons,add,pick,List.mem_cons,eq,false_or]
        exact ih
  refine ⟨W.map add,by simp [nodes,add,Function.comp_def],?_⟩
  funext i
  rw [vector,entry]
  split
  · exact ha i ‹_›
  · exact (gx.1 _ ‹_›).symm

end ShortProbe
end SymbolicRank.Uniform
