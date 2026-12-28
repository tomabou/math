import GMP.Execution.Code
import GMP.Near.Owners.Generate
import GMP.Time.Search.VEBIndex

/-!
# Scalar prices of two actual owner records

The ordered predecessor map occupies eight fields. The geometric-list
owner contains two thirteen-field shelves and another thirteen fields.
This module also executes the two exchanges used in `Window.work`,
with a code tree for the computation between them.
-/

namespace GMP.Execution.OwnerExample

open GMP.Near GMP.Near.Owners ScalarTrace

abbrev K := ZMod 2

def mapLayout : Format K true GMP.Search.VEB.Index :=
  .pair (.pair .index (.pair (.table (.scalar .index)) .sparse)) .sparse

def shelf : Format K true Geo.Shelf :=
  let dim : Format K true Geo.Dim := .pair .index (.pair .index (.pair .index (.pair .index .index)))
  let tag : GMP.Cost.Cell K Geo.Tag := .scalar (.pair .index (.pair .index (.pair .index .index)))
  .pair (.pair (.pair dim (.pair (.table (.scalar .index)) (.table tag))) .sparse) .sparse

def layout : Format K true Tile :=
  .pair (.pair .sparse (.pair (.pair .index .sparse) (.pair .sparse (.pair shelf shelf)))) .sparse

example : mapLayout.width = 8 := rfl
example : shelf.width = 13 := rfl
theorem fields : layout.width = 39 := rfl

variable {X R : Type}

def enter : Transfer K (Window.Request X) (ℕ × X × ℕ × Window.Table) :=
  .comp (.save .index (.fst (.fst .arg))) <|
  .comp .swap (.split .arg (.comp (.split .swap .arg) .assoc))

def turn : Transfer K (ℕ × X × Window.Table) (ℕ × Array Tile × X × Tile) :=
  .split .arg (.comp .unassoc (.comp (.split .swap .arg) .assoc))

def leave : Transfer K (ℕ × Array Tile × Tile × R) (R × ℕ × Window.Table) :=
  .comp .unassoc (.comp .unassoc (.comp .swap (.split .arg .assoc)))

def work (p : Code K (X × Tile) (Tile × R)) :
    Code K (Window.Request X) (Window.Table × R) :=
  .pipe (.input enter (.frame (.frame (.exchange layout)))) <|
  .pipe (.input turn (.frame (.frame p))) <|
  .input leave (.output (.frame (.exchange layout)) .swap)

def events : List Event :=
  .load :: .compare :: .guard :: (List.replicate 39 .load ++ List.replicate 39 .store)

theorem hit (a : Window.Table) (i : ℕ) (h : i < a.1.size) :
    (Code.exchange layout).eval (i,a) =
      ((a.1.set i a.2 h,a.1[i]),events) := by
  simp only [Code.eval,ScalarTrace.replace,h,↓reduceDIte,Format.access_eq,fields]
  rfl

theorem equation (p : Code K (X × Tile) (Tile × R)) (a : Window.Table) (i : ℕ) (x : X) :
    let u := (Code.exchange layout).eval (i,a)
    let z := p.eval (x,u.1.2)
    let v := (Code.exchange layout).eval (i,u.1.1,z.1.1)
    (work p).eval ((i,x),a) =
      ((v.1,z.1.2),u.2 ++ .assign :: (z.2 ++ .assign :: v.2)) := rfl

/-- The overhead is precisely two 81-event exchanges and two assignments.
The callback in the comparison below already pays its own scalar cost. -/
theorem price (p : Code K (X × Tile) (Tile × R))
    (a : Window.Table) (i : ℕ) (x : X) (h : i < a.1.size) :
    let z := p.eval (x,Window.fetch a i)
    let u := Window.work (fun v => erase (p.eval v)) ((i,x),a)
    let v := (work p).eval ((i,x),a)
    v.1 = u.1 ∧ v.2 = events ++ .assign :: (z.2 ++ .assign :: events) ∧
      u.2 = z.2.length + 12 ∧ v.2.length = z.2.length + 164 := by
  have second (t : Tile) := hit (a.1.set i a.2 h,t) i (by simpa)
  simp only [equation,hit a i h,second,Window.work_eq _ a i x h]
  have count : events.length = 81 := by decide
  simp only [Window.fetch,Window.put,Array.getElem?_eq_getElem h,Option.getD_some,
    Array.set_set,Array.getElem_set_self,Array.setIfInBounds,h,↓reduceDIte,erase,
    List.length_append,List.length_cons,count,true_and]
  omega

end GMP.Execution.OwnerExample
