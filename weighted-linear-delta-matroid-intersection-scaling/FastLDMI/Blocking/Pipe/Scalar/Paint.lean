import FastLDMI.Blocking.Pipe.Scalar.Colors

/-! Minimum selection over a finite axis. The accumulator carries a single optional index. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable (K : Type) [Field K] [DecidableEq K]

abbrev Search (I : Type) := (I → ℕ) × Finset I

def least (x : Search I) (i : I) (v : Option I) :=
  if i ∈ x.2 then
    match v with
    | none => some i
    | some j => if x.1 i < x.1 j then some i else v
  else v

def leastCode (d : Axis I) : Code K 180
    (fun x : (Search I × I) × Option I => least x.1.1 x.1.2 x.2) := by
  let q := Code.input K ((Search I × I) × Option I)
  let v := q.first.last
  let p := q.fst I
  let a := p.first.first.first
  let test := (a.atIdx d p.first.last).binary (a.atIdx d (Code.right K _ I)) .less
  refine Code.asFunction (Code.cap (Code.branch (q.first.first.last.mem d v)
    (Code.option q.last (v.use .yes) (Code.branch test ((v.fst I).use .yes) p.last))
    q.last) ?_) ?_
  · simp only [Atom.time];omega
  rintro ⟨⟨⟨g,s⟩,i⟩,v⟩
  cases v <;> simp [least]

def argmin (d : Axis I) (x : Search I) := d.indices.foldl (fun v i => least x i v) none

def argminCode (d : Axis I) : Code K (5+d.len*184) (argmin d) :=
  Code.fold d (.atom .no) (leastCode K d)

def leastOK (s : Finset I) (v : Option I) :=
  match v with
  | none => s = ∅
  | some i => i ∈ s ∧ ∀ j ∈ s, i ≤ j

def prefer (f : I → ℕ) (i : I) (r : Option I) :=
  match r with
  | none => some i
  | some j => if f i < f j then some i else r

theorem least_step (r : Option I) (h : leastOK U r) :
    leastOK (insert i U) (prefer o.key i r) := by
  unfold prefer
  cases r with
  | none =>
    change U = ∅ at h
    subst U;simp [leastOK]
  | some j =>
    obtain ⟨m,v⟩ := h
    dsimp only
    split
    next p =>
      refine ⟨mem_insert_self ..,?_⟩
      intro t r
      rcases mem_insert.mp r with rfl|w
      · exact le_rfl
      exact (o.increasing.lt_iff_lt.mp p).le.trans (v _ w)
    next p =>
      refine ⟨mem_insert_of_mem m,?_⟩
      intro t r
      rcases mem_insert.mp r with rfl|w
      · exact le_of_not_gt (fun e => p (o.increasing e))
      exact v _ w

theorem argmin_ok : leastOK U (argmin o.axis (o.key,U)) := by
  have f (xs : List I) (s : Finset I) (q : Option I) (h : leastOK s q) :
      leastOK (s ∪ (xs.toFinset ∩ U)) (xs.foldl (fun v i => least (o.key,U) i v) q) := by
    induction xs generalizing s q with
    | nil => simpa
    | cons i xs ih =>
      rw [List.foldl_cons]
      by_cases t : i ∈ U
      · have p : s ∪ ((i::xs).toFinset ∩ U) = insert i s ∪ (xs.toFinset ∩ U) := by
          ext; simp;grind
        rw [p]
        refine ih _ _ ?_
        simp only [least,t,if_true]
        exact least_step (o:=o) (i:=i) _ h
      have p : s ∪ ((i::xs).toFinset ∩ U) = s ∪ (xs.toFinset ∩ U) := by
        ext;simp;grind
      rw [p]
      simp only [least,t,if_false]
      exact ih _ _ h
  have p : o.axis.indices.toFinset ∩ U = U :=
    inter_eq_right.mpr (fun i _ => List.mem_toFinset.mpr (o.axis.contains i))
  simpa only [argmin,p,empty_union] using f o.axis.indices ∅ none rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
