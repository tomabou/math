import FastLDMI.Gate.Recursive.Frame

/-! # Any replay of a deterministic logger has the duration on its receipts

Command determinism is enough here. The internals of a parsed command
need not be unique as a sequence of pieces.
-/

namespace FastLDMI.Gate.Recursive
open Numeric Numeric.Entry Global CallTree
open CallTree.Recursive (Trace Tape Event steps walk Datum block spine body frames
  chainLog chain_time solve_iff body_time wrap)
noncomputable section
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3800
set_option maxHeartbeats 270000
set_option linter.unusedSectionVars false


variable {K : Type} [Field K] [DecidableEq K] {i : ℕ}
  {p q : Bank (rows i) i K} {j : Datum i K}
  {s : Raw.Bundle i K} {y : TS2.Recursive.Log i K} {t : ℕ}

def Clocked (a : Fragment) :=
  ∀ l, a.proceeds l → duration l = a.cost

theorem tick (x : Piece) : Clocked (.unit x) := by
  intro l h
  rw [Fragment.proceeds] at h
  subst l
  rfl

theorem task {A : Type} {r : Action A} {m : Plan r} {x : A} {t : ℕ} {h : r x t}
    (d : Action.Unique r) : Clocked (.effect m x t h) := by
  intro l g
  exact (d (m.erase g) h).2

theorem content (det : Numeric.Deterministic (Raw.machine p).op) (a : Atom p) :
    Clocked ((installed (Logger.room i) p).content a) := by
  have w := Raw.determinate (Logger.room i) p
  cases a with
  | entry e =>
    cases e with
    | field | build => exact tick _
    | mount => exact task w.mount
    | forest => exact task w.forest
  | engine e =>
    cases e with
    | instruction => exact tick _
    | command c =>
      have d : Action.Unique ((Raw.machine p).call c.source c.request) :=
        fun {_ _ _ _} e f => det e f
      exact task d
  | retrieval => exact task w.read
  | finalOp | field => exact tick _

theorem wrapped (det : Numeric.Deterministic (Raw.machine p).op) (l) (f) (h : f ∈ wrap p l) :
    Clocked f := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact content det a

theorem frame (det : Numeric.Deterministic (Raw.machine p).op) (v : Event p)
    (f) (h : f ∈ frames v) : Clocked f := by
  cases v with
  | unit =>
    simp only [frames,List.mem_singleton] at h
    subst f
    exact tick _
  | first =>
    rw [frames,List.mem_append] at h
    rcases h with h | h
    · exact wrapped det _ _ h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> exact tick _
  | next =>
    rw [frames,List.mem_append,List.mem_append] at h
    rcases h with (h | h) | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact tick _
    · exact wrapped det _ _ h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact tick _

theorem sequence {l : List Fragment} {i : List Piece} (s : Sequence l i)
    (h : ∀ a ∈ l, Clocked a) : duration i = sumCost l := by
  induction s with
  | nil => rfl
  | cons u _ ih =>
    rw [duration_append,h _ List.mem_cons_self _ u,
      ih (fun z e => h z (List.mem_cons_of_mem _ e))]
    rfl

theorem exact_time (det : Numeric.Deterministic (Raw.machine p).op)
    {f : Trace p} (r : steps p j f) :
    f.time = sumCost (chainLog p j f.last f.tape) := by
  apply sequence r.2
  intro a h
  rw [chainLog,List.mem_append,List.mem_append] at h
  rcases h with (h | h) | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact tick _
  · obtain ⟨v,_,m⟩ := List.mem_flatMap.mp h
    exact frame det v a m
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> exact tick _

end
end FastLDMI.Gate.Recursive
