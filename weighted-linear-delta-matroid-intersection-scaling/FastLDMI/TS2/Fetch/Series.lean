import FastLDMI.TS2.Fetch.Static
import FastLDMI.Arms.DNS.Main

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Fetch

open Dag
variable {n : ℕ} {K : Type} [Field K] [DecidableEq K] {k c : ℕ}
    {M : Fin n → Symbol (Fin n) K} {s t a w : Finset (Fin n)}
    {x : Symbol (Fin n) K} {u : List (Mark (Fin n) K)}
    {T : List (Fin n × Fin n)} {S : List (Script (Fin n) K)}
    {C : Dag.Board (Fin n) K}

open TF

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {B : Matrix V V K} {A : Site V K} {P : List (Site V K)}
    {s t : List V} {n m l i j : ℕ} {U W : List (Entry V K)}
    {E F : Engine V K} {o : AxesOrder} {D : Splitter V K}

theorem Plant.determined (p : Plant o B D A E n) (h : Determined D) :
    Unique E ∧ ∀ F m, Plant o B D A F m → E = F ∧ n = m := by
  refine Plant.rec (motive_1 := fun A E n _ =>
      Unique E ∧ ∀ F m, Plant o B D A F m → E = F ∧ n = m)
    (motive_2 := fun P U n _ =>
      UniqueEntries U ∧ ∀ W m, Germ o B D P W m → U = W ∧ n = m)
    ?_ ?_ ?_ ?_ p
  · intro A E t a e
    refine ⟨e.unique,fun F m w => ?_⟩
    cases w with
    | single _ f =>
      obtain ⟨rfl,rfl⟩ := e.same f
      exact ⟨rfl,rfl⟩
    | branch b => exact (b.not_ge a).elim
  · intro A E P U m b t a z _ v ih
    refine ⟨v.unique,fun F n w => ?_⟩
    cases w with
    | single b => exact (a.not_ge b).elim
    | branch _ i j k =>
      obtain ⟨rfl,rfl⟩ := h z i
      obtain ⟨rfl,rfl⟩ := ih.2 _ _ j
      obtain ⟨rfl,rfl⟩ := v.same ih.1 k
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

theorem Plant.same (p : Plant o B D A E n) (q : Plant o B D A F m) (h : Determined D) :
    E = F ∧ n = m := (p.determined h).2 _ _ q

theorem Plant.unique (p : Plant o B D A E n) (h : Determined D) :
    Unique E := (p.determined h).1

theorem Germ.same (p : Germ o B D P U n) (q : Germ o B D P W m) (h : Determined D) :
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

variable {k : ℕ} {d : Axis V} {h : V → V}

abbrev make (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) :=
  Plant standardOrder B (DNS.splitter d h B k)

theorem builds (d : Axis V) (w : Clean h B A.zone) (a : A.Active h B)
    (e : Fintype.card V ≤ 2^k) :
    Promise h B (DNS.splitter d h B k) standardOrder (DNS.budget k) k A :=
  prepared d w a ((card_le_univ _).trans e) (DNS.splits d h B e)

theorem stable (p : make d h B k A E n) (q : make d h B k A F m) :
    E = F ∧ n = m := p.same q (DNS.determined d h B k)

end Fetch

end
end FastLDMI.TS2
