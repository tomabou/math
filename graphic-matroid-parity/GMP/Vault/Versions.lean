import GMP.Vault.Borrow
import GMP.Queries.Ranks.Cells

/-! # Querying and extending the archive -/

namespace GMP.Vault

open GMP.Cost GMP.Panels GMP.Queries GMP.Reduction.ArrayCode
open GMP.Near.Fixed GMP.Structures
open GMP.Tour.History (Data)
open GMP.Panels.Thick (Today Four Query)
open GMP.Panels.Dispatch (Request Keys)

variable {E Y W X Z A : Type} {n m k i j t b d c : ℕ}
  {G : Instance (Fin n) (Fin m)} {x : X} {z : Z}
  {unit : Thick.Device W Data}

open Ranks.Port (result)
variable {a : ShelfOf Y} {u : E} {f : Reader E Y X Z} {y : Y}


theorem consult_spec (ok : result (f ((u,atDate a i),x)) (u,atDate a i) z c) :
    result (consult f ((u,a),i,x)) (u,a) z (c+13) := by
  rw [←flip_eq] at ok
  have eq := twice a i
  have h₁ := flip_cost a i
  have h₂ := flip_cost (flip a i).1 i
  unfold flip at h₁ h₂ ok eq
  simp only [result,consult,Cost.bind,Cost.frame,ok.1,ret]
  exact ⟨by rw [eq],by have := ok.2; simp only [Prod.mk.eta]; omega⟩

def single (y : Y) : Run (ShelfOf Y) :=
  Cost.bind (newArray ()) fun a => ret (a,y)

def later (z : ShelfOf Y × Y) : Run (ShelfOf Y) :=
  Cost.bind (appendCell z.1) fun a => ret (a,z.2)

theorem single_checked (cell : Cell Bit Y) : Checked Bit (single (Y := Y)) := by
  unfold single
  exact .invoke .unit (.lit .unit ()) (.newArray cell) (.value .swap)

theorem later_checked (cell : Cell Bit Y) : Checked Bit (later (Y := Y)) := by
  unfold later
  exact .pipe (.input .swap (.frame (.appendCell cell))) (.value .swap)

def Model (P : ℕ → Y → Prop) (t : ℕ) (a : ShelfOf Y) :=
  a.1.size = t ∧ ∀ i ≤ t, P i (atDate a i)

variable {P P' : ℕ → Y → Prop}

theorem first (on : P 0 y) : Model P 0 (single y).1 :=
  ⟨rfl,by intro i hi; rw [show i = 0 by omega]; exact on⟩

theorem current (m : Model P t a) : atDate a t = a.2 := by
  simp [atDate,Array.getElem?_eq_none (m.1.le)]

theorem old (m : Model P t a) (y : Y) (le : i ≤ t) :
    atDate (later (a,y)).1 i = atDate a i := by
  rcases le.eq_or_lt with rfl|lt
  · rw [current m]
    simp only [later,Cost.bind,appendCell,ret,atDate,Array.getElem?_push,m.1]
    simp
  simp [later,Cost.bind,appendCell,ret,atDate,Array.getElem?_push,m.1,lt,lt.ne]

theorem next (m : Model P t a) (same : ∀ i ≤ t, ∀ y, P i y → P' i y)
    (today : P' (t+1) y) : Model P' (t+1) (later (a,y)).1 := by
  refine ⟨by simp [later,Cost.bind,appendCell,ret,m.1],?_⟩
  intro i hi
  rcases hi.eq_or_lt with eq | lt
  · subst i
    simpa [later,Cost.bind,appendCell,ret,atDate,m.1] using today
  have le := Nat.le_of_lt_succ lt
  rw [old m y le]
  exact same i le _ (m.2 _ le)

end GMP.Vault
