import FastLDMI.Blocking.Renumber
import FastLDMI.Blocking.Layers
import FastLDMI.Blocking.SeqRun

/-!
The two directions of the external index map are dense lookup tables.
Rows change coordinate order once on entry, and only retained
witnesses are converted back on exit.
-/

namespace FastLDMI.Blocking.Layers
open Sparse MM Emit Forest
open Sparse.Step (fee)
variable {U X Y K : Type} {n d w : ℕ}

def translate (e : X ≃ Y) (v : Word X K) : Result (Word Y K) :=
  match v with
  | none => ⟨none,2+1⟩
  | some ((i,x),(j,y)) =>
    ⟨some ((e i,x),(e j,y)),2+1+2+2+2+(1+1)+(1+1)+2+2+2+2⟩

theorem translate_spec (e : X ≃ Y) (v : Word X K) :
    (translate e v).value = renameWord e v ∧ (translate e v).cost ≤ 21 := by
  cases v <;> exact ⟨rfl,of_decide_eq_true rfl⟩

def translateRows (e : X ≃ Y) (r : Fin n → Word X K) :=
  tabulate (.given n) fun i =>
    let q := translate e (r i)
    (⟨q.value,1+2+q.cost⟩ : Result (Word Y K))

theorem translateRows_spec (e : X ≃ Y) (r : Fin n → Word X K) :
    (translateRows e r).value = renameRows e r ∧
      (translateRows e r).cost ≤ 3+27*n := by
  let f := fun i =>
    let q := translate e (r i)
    (⟨q.value,1+2+q.cost⟩ : Result (Word Y K))
  have u (i) : (f i).cost ≤ 24 := Nat.add_le_add_left (translate_spec e (r i)).2 3
  obtain ⟨v,c⟩ := tabulate_spec (.given n) f u
  refine ⟨v.trans ?_,c.trans ?_⟩
  · funext i
    exact (translate_spec e (r i)).1
  simp only [loopCost]; omega

def translateEntry (e : X ≃ Y) (a : Entry U X K) :=
  let v := translate e a.1
  (⟨(v.value,a.2),2+2+v.cost+2⟩ : Result (Entry U Y K))

def translateShelf (e : X ≃ Y) (s : Shelf U X K) :=
  let v := Seq.maps (translateEntry e) s.2
  (⟨(s.1,v.value),2+2+v.cost+2⟩ : Result (Shelf U Y K))

theorem translateShelf_spec (e : X ≃ Y) (s : Shelf U X K) :
    (translateShelf e s).value = renameShelf e s ∧
    (translateShelf e s).cost ≤ 9+36*s.2.length := by
  have a (i : Entry U X K) : (translateEntry e i).value = renameEntry e i ∧
      (translateEntry e i).cost ≤ 27 := by
    have h := translate_spec e i.1
    simp only [translateEntry,renameEntry,h.1]
    exact ⟨trivial,by omega⟩
  obtain ⟨x,y⟩ := Seq.maps_le (translateEntry e) s.2 (renameEntry e)
    (fun i => (a i).1) (fun i => (a i).2)
  simp only [translateShelf,x]
  exact ⟨rfl,by omega⟩

def translateBook (e : X ≃ Y) (L : List (Shelf U X K)) :=
  Seq.maps (translateShelf e) L

theorem translateBook_spec (e : X ≃ Y) (L : List (Shelf U X K)) :
    (translateBook e L).value = L.map (renameShelf e) ∧
    (translateBook e L).cost ≤ 3+18*L.length+36*supply L := by
  obtain ⟨x,y⟩ := Seq.maps_spec (translateShelf e) L (renameShelf e)
    (fun i => 9+36*i.2.length) (fun i => (translateShelf_spec e i).1)
    (fun i _ => (translateShelf_spec e i).2)
  rw [tally_add,tally_const,tally_mul] at y
  exact ⟨x,y.trans (by unfold supply; omega)⟩

variable [Field K] [DecidableEq K] [Fintype X] [DecidableEq X]

def externalSolve (e : X ≃ Fin w) (A : Forest.Mat K n) (T : Cols n)
    (m : Fin n → Fin n) (g : Fin n → ℤ) (flag : Fin n → Bool)
    (rows : Fin n → Word X K) (o : Fin n) (h : ℕ) :=
  let r := translateRows e rows
  let l := solve (K:=K) ⟨A,T,m,g,flag,r.value,o,h⟩
  let z := translateBook e.symm l.value
  (⟨z.value,2+r.cost+8+1+l.cost+1+2+z.cost⟩ : Result (List (Shelf (Fin n) X K)))

theorem externalSolve_spec {R : Records (Fin n) K} {T : Cols n}
    {o : Fin n} {h : ℕ} {rows : Fin n → Word X K} (e : X ≃ Fin w)
    (a : Plane R o h) (u : Listed R.A T) (b : FitPair R o rows) :
    let r := externalSolve e R.A T R.m R.g (mask R) rows o h
    Rack R o rows (R.g o) (limit R o h) r.value ∧
    r.cost ≤ 50100*((h+1)*(1+n)+mass T)*(fee n+fee w)+36*supply r.value := by
  obtain ⟨v,c⟩ := translateRows_spec e rows
  let z := solve (inputs R T o h (renameRows e rows))
  obtain ⟨p,q⟩ := solve_spec a u (b.change e)
  obtain ⟨l,j⟩ := translateBook_spec e.symm z.value
  simp only [externalSolve,v,show
    solve (K:=K) ⟨R.A,T,R.m,R.g,mask R,renameRows e rows,o,h⟩ = z from rfl,l,supply_rename]
  refine ⟨p.restore e,?_⟩
  have low := a.nonneg
  have lh : z.value.length ≤ 2*h := p.length.le.trans (by unfold limit; omega)
  change z.cost ≤ bound T h w at q
  have := fee_ge n
  have wn := Nat.mul_le_mul_left n this
  have wh := Nat.mul_le_mul_left h this
  simp only [bound,mul_add,add_mul,mul_assoc,mul_one,one_mul] at q ⊢
  omega

end FastLDMI.Blocking.Layers
