import FastLDMI.Blocking.ArrayRun

/-! Preparing a postorder. Measure every input mask by a scalar scan.
Each insertion-sort comparison then reads two stored counts. -/
namespace FastLDMI.Blocking.Emit
open LDMI Finset MM

variable {X A : Type} [DecidableEq X]
    {x y : X} {m n : ℕ} {a : Axis X}

structure Stamp (X : Type) where
  cut : Finset X
  count : ℕ
  correct : count = cut.card

def stamp (C : Finset X) : Stamp X := ⟨C,C.card,rfl⟩

abbrev Marked (X : Type) := Stamp X × ℕ

def tagged (p : Finset X × ℕ) : Marked X := (stamp p.1,p.2)

def tag (a : Axis X) (p : Finset X × ℕ) : Result (Marked X) :=
  let t := cardinal a p.1
  ⟨(⟨p.1,t.value,(cardinal_spec a p.1).1⟩,p.2),2+2+t.cost+2+2⟩

theorem tag_spec (a : Axis X) (p : Finset X × ℕ) :
    (tag a p).value = tagged p ∧ (tag a p).cost ≤ 20+16*a.len := by
  obtain ⟨e,k⟩ := cardinal_spec a p.1
  simp only [tag,tagged,stamp]
  exact ⟨by congr 2,by omega⟩

def before (x y : Finset X) := x.card ≤ y.card

instance : DecidableRel (before (X:=X)) := fun x y =>
  inferInstanceAs (Decidable (x.card ≤ y.card))

def insertCut (u : Stamp X) : List (Stamp X) → Result (List (Stamp X))
  | [] => ⟨[u],2+1+3⟩
  | i::L =>
    if u.count ≤ i.count then ⟨u::i::L,2+1+2+1+1+3⟩
    else
      let r := insertCut u L
      ⟨i::r.value,2+2+2+1+1+2+r.cost+3⟩

omit [DecidableEq X] in
theorem insert_spec (u : Stamp X) (L : List (Stamp X)) :
    (insertCut u L).value.map Stamp.cut = (L.map Stamp.cut).orderedInsert before u.cut ∧
    (insertCut u L).cost ≤ 6+13*L.length := by
  induction L with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i L ih =>
    obtain ⟨a,b⟩ := ih
    simp only [insertCut,List.map_cons,List.orderedInsert_cons,List.length_cons,Stamp.correct,before]
    split <;> simp only [List.map_cons,a] <;> exact ⟨trivial,by omega⟩

def orderCuts : List (Stamp X) → Result (List (Stamp X))
  | [] => ⟨[],2+1⟩
  | i::L =>
    let s := orderCuts L
    let z := insertCut i s.value
    ⟨z.value,2+2+1+s.cost+2+z.cost⟩

omit [DecidableEq X] in
theorem order_spec (L : List (Stamp X)) :
    (orderCuts L).value.map Stamp.cut = (L.map Stamp.cut).insertionSort before ∧
    (orderCuts L).cost ≤ 3+13*L.length^2 := by
  induction L with
  | nil => exact ⟨rfl,by simp [orderCuts]⟩
  | cons i L ih =>
    obtain ⟨p,q⟩ := ih
    obtain ⟨t,v⟩ := insert_spec i (orderCuts L).value
    have e := congrArg List.length p
    rw [List.length_map,List.length_insertionSort,List.length_map] at e
    simp only [orderCuts,t,p,List.map_cons,List.insertionSort_cons,List.length_cons]
    exact ⟨trivial,by nlinarith⟩

def stagesOf (a : Axis X) (L : List (Finset X × ℕ)) :=
  let v := Seq.maps (tag a) L
  let s := Seq.maps (fun x => ⟨x.1,1⟩) v.value
  let y := orderCuts s.value
  (⟨(v.value,y.value),2+v.cost+1+s.cost+1+y.cost+2⟩ :
    Result (List (Marked X) × List (Stamp X)))

theorem stages_spec (a : Axis X) (L : List (Finset X × ℕ)) (h : L.length ≤ a.len) :
    let r := stagesOf a L
    r.value.1 = L.map tagged ∧
    r.value.2.map Stamp.cut = (L.map Prod.fst).insertionSort (fun i j => i.card ≤ j.card) ∧
    r.cost ≤ 50*(a.len+1)^2 := by
  obtain ⟨v,c⟩ := Seq.maps_le (tag a) L tagged (fun i => (tag_spec a i).1)
    (fun i => (tag_spec a i).2)
  obtain ⟨s,k⟩ := Seq.maps_le (T:=1) (fun x => ⟨x.1,1⟩) (L.map tagged) Prod.fst
    (fun _ => rfl) (fun _ => le_rfl)
  obtain ⟨y,z⟩ := order_spec ((L.map tagged).map Prod.fst)
  simp only [List.length_map] at k z
  simp only [stagesOf,v,s,y]
  exact ⟨trivial,by rw [List.map_map,List.map_map]; rfl,by nlinarith⟩

end FastLDMI.Blocking.Emit
