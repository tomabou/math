import GMP.Queries.Tracks.Moving

/-!
# A short query translated to a chosen reference date
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}
open Channels
open Ranks (RowAt ColAt CutAt)
variable {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}

open GMP.Structures.Generation (WithState)

abbrev Signal := Twins × Rays
abbrev Probe := ℕ × GMP.Panels.Dispatch.Request

structure Source (E : Type) where
  run : WithState E Probe Signal
  checked : Checked Bit run
  rate : ℕ → ℕ
  poly : Poly rate

def key (L : ℕ) (A : ℕ → ℕ) (c : ℕ) (z : Signal) : Rays :=
  if Classes.family c then request z.1 else applyRanks (rank L A) 3 z.2

def resolve (z : Data × ℕ × ℕ × Signal) : Run (Data × Rays) :=
  branch (select z.2.2.1)
    (fun _ => ret (z.1,request z.2.2.2.1))
    (fun _ => ranks 3 (z.1,z.2.1,z.2.2.2.2))

theorem resolve_checked : Checked Bit resolve := by
  unfold resolve request terms
  certify_cost [select_expr,ranks_checked 3]

def readCol (p : Source E) (z : (E × Data) × ColAt) : Run ((E × Data) × Rays) :=
  Cost.bind (frame p.run ((z.1.2,z.2.1,z.2.2.1),z.1.1,z.2.2)) fun v =>
  let u := frame resolve (v.2.1,v.1.1,v.1.2.1,v.1.2.2,v.2.2)
  (((u.1.1,u.1.2.1),u.1.2.2),u.2)

theorem readCol_checked (p : Source E) : Checked Bit (readCol p) := by
  unfold readCol
  certify_cost [p.checked,resolve_checked]

variable {l : Ledger G} {p : Source E} {w : Signal}

theorem resolve_spec (h : l.Sees Q bits D) (hi : i ≤ l.time) (c : ℕ) (w : Signal) :
    Port.result (resolve (D,i,c,w)) D (key (room n m) (l.pos i) c w)
      (price 3 (travelCost bits)+6) := by
  have ok := h.ranks hi 3 w.2
  have := ok.2
  cases hc : Classes.family c <;>
    simp only [Port.result,resolve,select_eq,branch,ret,key,hc,Bool.false_eq_true,
      ↓reduceIte]
  · exact ⟨ok.1,by omega⟩
  · exact ⟨trivial,by omega⟩

theorem readCol_spec (a : l.Sees Q bits D) (hi : i ≤ l.time)
    (eq : Port.result (p.run (y,c,r)) y w (p.rate h)) :
    Port.result (readCol p ((y,D),i,c,r)) (y,D) (key (room n m) (l.pos i) c w)
      (p.rate h+price 3 (travelCost bits)+7) := by
  have ok := resolve_spec a hi c w
  simp only [Port.result,readCol,Cost.bind,frame,eq.1,ok.1]
  have := ok.2
  have := eq.2
  exact ⟨trivial,by omega⟩

def Value (l : Ledger G) (w : Signal) (c : ℕ) (u : Badge) :=
  if Classes.family c then atClass u.2.1 w.1.1 + atClass u.2.1 w.1.2
  else score l w.2 u

def Fits (n m L : ℕ) (w : Signal) :=
  w.1.1 < L ∧ w.1.2 < L ∧ Within 3 w.2 (room n m)

theorem fits (real : Realizes G s rot (a i)) (f : Fits n m L w) (le : room n m ≤ L) :
    Within 3 (key (room n m) (a i) c w) L := by
  by_cases hc : Classes.family c = true
  · have ee : key (room n m) (a i) c w = request w.1 := ite_eq_left hc
    rw [ee]
    exact request_fits f.1 f.2.1
  · have ee : key (room n m) (a i) c w = applyRanks (rank (room n m) (a i)) 3 w.2 :=
      ite_eq_right hc
    rw [ee]
    intro j hj
    rw [apply_valid (d := 3) (y := w.2) f.2.2] at hj
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
    exact (real.ordered.bound (f.2.2 _ hu)).trans_le le

end GMP.Queries.Tracks
