import FastLDMI.Arms.Dag.Determined
import FastLDMI.Arms.TF.Solve

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TF
open Dag Polar

variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {B : Matrix V V K} {A : Site V K} {P : List (Site V K)}
    {s t : List V} {n m l i j : ℕ} {U W : List (Entry V K)}
    {E F : Engine V K} {o : AxesOrder} {D : Splitter V K}

def Unique (E : Engine V K) := ∀ {i s t n m}, E.fetch i s n → E.fetch i t m → s = t ∧ n = m

def UniqueEntries (U : List (Entry V K)) := ∀ u ∈ U, Unique u.api

def Determined (D : Splitter V K) :=
  ∀ {A P Q s t}, D A P s → D A Q t → P = Q ∧ s = t

omit [DecidableEq V] [Field K] [DecidableEq K] in
theorem Collect.same {w : Finset (Fin n)} (p : Collect w l U s i)
    (q : Collect w l U t j) (u : UniqueEntries U) : s = t ∧ i = j := by
  induction p generalizing t j with
  | nil => cases q;exact ⟨rfl,rfl⟩
  | skip v _ ih =>
    cases q with
    | skip _ a =>
      obtain ⟨rfl,rfl⟩ := ih a (fun _ m => u _ (.tail _ m))
      exact ⟨rfl,rfl⟩
    | take w _ _ => exact absurd (v.symm.trans w) (by simp)
  | take v z _ ih =>
    cases q with
    | skip w _ => exact absurd (v.symm.trans w) (by simp)
    | take w y a =>
      obtain rfl := Option.some.inj (v.symm.trans w)
      obtain ⟨rfl,rfl⟩ := ih a (fun _ m => u _ (.tail _ m))
      obtain ⟨rfl,rfl⟩ := u _ (.head _) z y
      exact ⟨rfl,rfl⟩

omit [DecidableEq V] in
theorem joined_unique {O : Order (Fin n)}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} (u : UniqueEntries U) :
    Unique (joined U O C J) := by
  intro i s t b d p q
  change Retrieve U O C J i s b at p
  change Retrieve U O C J i t d at q
  cases p with
  | @atIndex k w c _ _ z g =>
    generalize h : k.val = i at q
    cases q with
    | atIndex v r =>
      obtain rfl := Fin.ext h
      obtain ⟨rfl,rfl⟩ := z.same v
      obtain ⟨rfl,rfl⟩ := g.same r u
      exact ⟨rfl,rfl⟩

omit [DecidableEq K] in
theorem Tiny.same (p : Tiny A E n) (q : Tiny A F m) : E = F ∧ n = m := by
  cases p with
  | read e =>
    cases q with
    | read d =>
      obtain ⟨rfl,t⟩ := List.cons.inj (e.symm.trans d)
      obtain rfl := (List.cons.inj t).1
      exact ⟨rfl,rfl⟩

omit [DecidableEq K] in
theorem Tiny.unique (p : Tiny A E n) : Unique E := by
  cases p
  intro i s t n m a b
  exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

omit [DecidableEq V] in
theorem Stitch.same (p : Stitch o B A U E n) (q : Stitch o B A U F m) :
    E = F ∧ n = m := by
  cases p with
  | compile e =>
    cases q with
    | compile d =>
      obtain ⟨rfl,rfl⟩ := e.same d
      exact ⟨rfl,rfl⟩

omit [DecidableEq V] in
theorem Stitch.unique (p : Stitch o B A U E n) (u : UniqueEntries U) : Unique E := by
  cases p
  exact joined_unique u

end FastLDMI.Arms.TF

