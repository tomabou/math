import FastLDMI.Audit.Sites.Guard
import FastLDMI.Audit.Sites.Weave

/-!
A replacement of the row outside its allocated region does not affect
the selected pivot or any registration. All owners used by restore are
local by `Guards.assign`. Equalities below also preserve the operations
taken on both branches of the conditional registration.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Coat Arms.TJ.Shield
variable {D : Finset V} {u : V → V} {E : TF.Engine V K} {l : List V}
    {A : Label V K} {z : Pins V} {g : V → K} [DecidableEq K]

theorem local_choose (a : AgreeRows l A.normal g) (D : Finset V) :
    Coat.choose D A.site l = Coat.choose D (A.withRow g).site l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨e,t⟩ := List.forall_mem_cons.mp a
    rw [Coat.choose,Coat.choose,ih t]
    simp only [Label.withRow,Label.site,e]

theorem local_assign (a : AgreeRows l A.normal g)
    (xs : List V) (D : Finset V) (u : V → V) (E : TF.Engine V K) (z : Pins V) :
    assignRows xs D u A.site E z l = assignRows xs D u (A.withRow g).site E z l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨e,t⟩ := List.forall_mem_cons.mp a
    rw [assignRows,assignRows,ih t]
    simp only [Label.withRow,Label.site,e]

theorem local_finish (a : AgreeRows A.rows A.normal g)
    (D : Finset V) (u : V → V) (E : TF.Engine V K) (mask : ℕ → Bool) :
    finishRows A.rows D u A.site E mask =
      finishRows A.rows D u (A.withRow g).site E mask := by
  simp only [finishRows,pinsRows,local_assign a,local_choose a]
  rfl

omit [Field K] [DecidableEq K] in
theorem other_mem {x : V} (a : x ∈ l) : other l x ∈ l := by
  cases l with
  | nil => contradiction
  | cons i l =>
    cases l with
    | nil => simp [other] at *; grind
    | cons j l =>
      simp only [other,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
      split <;> simp

theorem local_base (b : A.pivot ∈ A.rows) (a : AgreeRows A.rows A.normal g)
    (D : Finset V) (u : V → V) :
    baseRows A.rows A.site D u = baseRows A.rows (A.withRow g).site D u := by
  have z : other A.rows A.site.pivot ∈ A.rows := other_mem b
  simp only [baseRows]
  rw [local_leaf z a,local_finish a]
  rfl

variable [Fintype V]
open Arms.TJ.Shield

omit [Fintype V] in
theorem choose_inside (a : A.pivot ∈ A.rows) (D : Finset V) :
    (Coat.choose D A.site A.rows).result ∈ A.rows := by
  suffices ∀ l, (∀ i ∈ l, i ∈ A.rows) → (Coat.choose D A.site l).result ∈ A.rows from
    this A.rows (fun _ e => e)
  intro l
  induction l with
  | nil => exact fun _ => a
  | cons i l ih =>
    intro e
    obtain ⟨b,t⟩ := List.forall_mem_cons.mp e
    rw [Coat.choose]
    dsimp only
    split
    · exact b
    exact ih t

theorem reply_here (b : A.pivot ∈ A.rows) (r : Reads A.site.zone E)
    (D : Finset V) (u : V → V) (mask : ℕ → Bool) :
    let o := (finishRows A.rows D u A.site E mask).result
    o.pivot ∈ A.site.zone ∧ Reads A.site.zone o.api :=
  ⟨List.mem_toFinset.mpr (choose_inside b D),
    r.finish (fun _ w => List.mem_toFinset.mpr w) D u mask⟩

end FastLDMI.Audit.Sites
