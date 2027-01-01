import FastLDMI.Arms.TF.Unique

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {B : Matrix V V K} {A : Site V K} {P : List (Site V K)}
    {s t : List V} {n m l i j : ℕ} {U W : List (Entry V K)}
    {E F : Engine V K} {o : AxesOrder} {D : Splitter V K}

theorem Build.determined (p : Build o B D A E n) (h : Determined D) :
    Unique E ∧ ∀ F m, Build o B D A F m → E = F ∧ n = m := by
  refine Build.rec (motive_1 := fun A E n _ =>
      Unique E ∧ ∀ F m, Build o B D A F m → E = F ∧ n = m)
    (motive_2 := fun P U n _ =>
      UniqueEntries U ∧ ∀ W m, Grow o B D P W m → U = W ∧ n = m)
    ?_ ?_ ?_ ?_ p
  · intro A E t a e
    refine ⟨e.unique,fun F m w => ?_⟩
    cases w with
    | single _ f =>
      obtain ⟨rfl,rfl⟩ := e.same f
      exact ⟨rfl,rfl⟩
    | branch b => exact (b.not_ge a).elim
  · intro A E P U m b t a z _ v ih
    refine ⟨v.unique ih.1,fun F n w => ?_⟩
    cases w with
    | single b => exact (a.not_ge b).elim
    | branch _ i j k =>
      obtain ⟨rfl,rfl⟩ := h z i
      obtain ⟨rfl,rfl⟩ := ih.2 _ _ j
      obtain ⟨rfl,rfl⟩ := v.same k
      exact ⟨rfl,rfl⟩
  · exact ⟨by simp [UniqueEntries],fun _ _ w => by cases w; exact ⟨rfl,rfl⟩⟩
  intro A E P U s t _ _ ih jh
  constructor
  · intro u m
    rcases List.mem_cons.mp m with rfl|e
    · exact ih.1
    exact jh.1 u e
  intro W m w
  cases w with
  | cons a b =>
    obtain ⟨rfl,rfl⟩ := ih.2 _ _ a
    obtain ⟨rfl,rfl⟩ := jh.2 _ _ b
    exact ⟨rfl,rfl⟩

theorem Build.same (p : Build o B D A E n) (q : Build o B D A F m) (h : Determined D) :
    E = F ∧ n = m := (p.determined h).2 _ _ q

theorem Build.unique (p : Build o B D A E n) (h : Determined D) :
    Unique E := (p.determined h).1

theorem Grow.same (p : Grow o B D P U n) (q : Grow o B D P W m) (h : Determined D) :
    U = W ∧ n = m := by
  induction P generalizing U W n m with
  | nil => cases p;cases q;exact ⟨rfl,rfl⟩
  | cons i P ih =>
    cases p with
    | cons a b =>
      cases q with
      | cons x y =>
        obtain ⟨rfl,rfl⟩ := a.same x h
        obtain ⟨rfl,rfl⟩ := ih b y
        exact ⟨rfl,rfl⟩

end FastLDMI.Arms.TF

