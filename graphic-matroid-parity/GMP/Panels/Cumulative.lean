import GMP.Panels.Determinant

/-!
# Exact cumulative extension theorem for the executable sweep

A candidate may contain singular proper prefixes. Only a committed
prefix is eliminated in the theorem about continuations. In particular
the last two-by-two test is equivalent to keeping every cumulative minor
of the original rectangles nonsingular.
-/

namespace GMP.Panels.Program

open UMP.Root UMP.Root.UnitStep

variable {n r : ℕ} {ds : List ℕ}

/-- The source positions must be initially active and pairwise distinct. -/
def Sources (a : Fin n → Bool) (xs : List (Fin n)) : Prop :=
  xs.Nodup ∧ ∀ i ∈ xs, a i = true

theorem sources_step {a : Fin n → Bool} {i j : Fin n}
    (h : a i = true ∧ a j = true ∧ i ≠ j) (xs : List (Fin n)) :
    Sources a (i::j::xs) ↔ Sources (erase a i j) xs := by
  rw [Sources,Sources,List.nodup_cons,List.nodup_cons]
  constructor
  · rintro ⟨⟨hi,hj,hd⟩,k⟩
    refine ⟨hd,fun x hx => ?_⟩
    have xi : x ≠ i := fun e => hi (List.mem_cons_of_mem j (e ▸ hx))
    have xj : x ≠ j := fun e => hj (e ▸ hx)
    simpa only [erase,xi,xj,or_self,ite_false] using
      k x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  · rintro ⟨hd,k⟩
    have ni : i ∉ xs := fun hi => by simpa [erase] using k i hi
    have nj : j ∉ xs := fun hj => by simpa [erase] using k j hj
    refine ⟨⟨by simp [h.2.2,ni],nj,hd⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with eq | hx
    · exact eq.symm ▸ h.1
    rcases List.mem_cons.mp hx with eq | hx
    · exact eq.symm ▸ h.2.1
    have xh := k x hx
    unfold erase at xh
    split at xh
    · contradiction
    · exact xh

def firstBlock (p : Pick n (r::ds)) : Minor.Block (Fin r) (Fin n) :=
  (p.2.1,p.1)

/-- At each depth take both indices of every committed choice. No test
is imposed on smaller subsets of the choices. -/
def Cumulative (n : ℕ) : (ds : List ℕ) → Matrices n ds → List (Pick n ds) → Prop
  | [] => fun a ps => Sources a (ps.flatMap fun p => [p.1.1,p.1.2])
  | _::ds => fun a ps =>
    (Minor.full a.1 (ps.map firstBlock)).det ≠ 0 ∧
      Cumulative _ ds a.2 (ps.map Prod.snd)

theorem cumulative_empty (n : ℕ) (ds : List ℕ) (a : Matrices n ds) :
    Cumulative n ds a [] := by
  induction ds generalizing n with
  | nil => exact ⟨List.nodup_nil,by simp⟩
  | cons r ds ih => exact ⟨Minor.regular_empty _,ih r a.2⟩

theorem cumulative_one (n : ℕ) (ds : List ℕ) (a : Matrices n ds) (p : Pick n ds) :
    Cumulative n ds a [p] ↔ Satisfies (Regular n ds) a p := by
  induction ds generalizing n with
  | nil =>
    simp [Cumulative,Sources,Satisfies,Regular,OriginPath,and_comm,and_assoc]
  | cons r ds ih =>
    exact and_congr (Minor.regular_one a.1 (firstBlock p)) (ih r a.2 p.2)

/-- The tail can be an arbitrary whole exchange. It need not already
be executable by a sequence of single successes. -/
theorem cumulative_step (n : ℕ) (ds : List ℕ) (a : Matrices n ds) (p : Pick n ds)
    (hp : Satisfies (Regular n ds) a p) (ps : List (Pick n ds)) :
    Cumulative n ds a (p::ps) ↔ Cumulative n ds (pivot n ds a p) ps := by
  induction ds generalizing n with
  | nil =>
    exact sources_step (a := a) (i := p.1.1) (j := p.1.2) hp
      (ps.flatMap fun x => [x.1.1,x.1.2])
  | cons r ds ih =>
    have legal : Minor.Legal a.1 (firstBlock p) := hp.1
    have low : Satisfies (Regular r ds) a.2 p.2 := hp.2
    have eq : pivot n (r::ds) a p =
        (update (Minor.toPivot legal) a.1,pivot r ds a.2 p.2) := by
      have cross : Cross (a.1 p.1.1) (a.1 p.1.2) p.2.1.1 p.2.1.2 := hp.1
      simp only [pivot]
      erw [dite_eq_left cross]
      rfl
    rw [eq]
    exact and_congr (Minor.regular_step legal (ps.map firstBlock))
      (ih r a.2 p.2 low (ps.map Prod.snd))

variable {a b : Matrices n ds} {ps : List (Pick n ds)}

/-- An explicit Schur complement identity for all depths simultaneously. -/
theorem Run.remainder (h : Run n ds a ps b) (ys : List (Pick n ds)) :
    Cumulative n ds a (ps ++ ys) ↔ Cumulative n ds b ys := by
  induction h with
  | nil => rfl
  | @cons a b p ps hp _ ih =>
    rw [List.cons_append,cumulative_step n ds a p hp]
    exact ih

theorem Run.cumulative (h : Run n ds a ps b) : Cumulative n ds a ps := by
  simpa only [List.append_nil] using (h.remainder []).mpr (cumulative_empty n ds b)

/-- The program makes a cumulative, regular selection and stops below
the cap only when no queried pair enlarges that original selection. -/
theorem cumulative_sweep (n : ℕ) (ds : List ℕ) (a : Matrices n ds)
    (qs : List (Fin n × Fin n)) (cap : ℕ) :
    let result := run n ds a qs cap
    Cumulative n ds a result.chosen ∧
    result.chosen.length ≤ cap ∧
    result.attempts ≤ 4 * (n + ds.sum) + result.chosen.length * ds.length ∧
    (result.chosen.length < cap → ∀ i j, (i,j) ∈ qs →
      ¬ ∃ path, Cumulative n ds a (result.chosen ++ [((i,j),path)])) := by
  obtain ⟨trace,limit,bill,miss⟩ := run_spec n ds a qs cap
  refine ⟨trace.cumulative,limit,bill,?_⟩
  rintro below i j mem ⟨t,yes⟩
  have h := (trace.remainder [((i,j),t)]).mp yes
  exact miss below i j mem ⟨t,(cumulative_one _ _ _ _).mp h⟩

end GMP.Panels.Program
