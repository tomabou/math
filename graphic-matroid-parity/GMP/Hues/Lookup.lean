import GMP.Hues.Selection

/-!
# Selecting a row outside one exclusion using two representatives
-/

namespace GMP.Hues.Private

open GMP.Cost GMP.Panels GMP.Queries GMP.Near GMP.Near.Prefix

def inspectList (p : Console × ℕ × ℕ) : Run (Console × ℕ) :=
  Cost.bind (frame base.layer.get (p.2.2,p.1,p.2.1))
    (filterAnswer access.palette.indirect.layer)

theorem inspect_checked : Checked Bit inspectList := by
  have mv : Move Bit (fun p : Console × ℕ × ℕ => (p.2.2,p.1,p.2.1)) := by certify_cost
  exact .pipe (.input mv (.frame base.layer.checkedGet))
    (checkedFilter access.palette.indirect.layer)

variable {N : ℕ} {u : Front (Fin N)} {z : Hues.State} {a : Data}
  {d : Directory} {g : Array ℕ} {x : Roster}

theorem inspect_bound : ∃ c, ∀ {N : ℕ} {u : Front (Fin N)} {z : Hues.State} {a : Data}
    {d : Directory} {g : Array ℕ} {x : Roster},
    Live a u x g d → Hues.Valid u z → ∀ y : Header, ∀ ban : Classes.Ban,
    let W := lists u z x.2.1 d
    let v := inspectList (((x.2.1,z),x.2.2),x.1.value (address y),(reference (z,ban)).1)
    W.valid v.1.1 ∧ Union.Result (selected a u y ban) v.1.2 ∧
      v.2 + W.bank v.1.1 ≤ bank x + c := by
  obtain ⟨c,bd⟩ := (pickFormula access.palette.indirect.layer).bounded
  refine ⟨2*factor+12+c+2,?_⟩
  intro N u z a d g x h ok y ban
  let W := lists u z x.2.1 d
  let e : Console := ((x.2.1,z),x.2.2)
  let b := x.1.value (address y)
  let r := (reference (z,ban)).1
  have good : W.valid e := ⟨⟨rfl,rfl,ok⟩,h.stored z⟩
  obtain ⟨valid,answer,cost⟩ := (h.laws z).get e good b (h.range y)
  have hit := (h.colors z).pick_ok valid (ok.reference ban).1 (h.range y) answer
  rw [h.excludes ok] at hit
  have pay := bd ((base.layer.get (e,b)).1.1,r,(base.layer.get (e,b)).1.2)
  change (base.layer.get (e,b)).2 + W.bank (base.layer.get (e,b)).1.1 ≤
    2*factor+12+(0+bank x) at cost
  change W.valid (inspectList (e,b,r)).1.1 ∧
    Union.Result (selected a u y ban) (inspectList (e,b,r)).1.2 ∧
    (inspectList (e,b,r)).2 + W.bank (inspectList (e,b,r)).1.1 ≤ _
  simp only [inspectList,Cost.bind,frame,filterAnswer,
    (pickFormula access.palette.indirect.layer).value,ret]
  exact ⟨valid,hit,by omega⟩

theorem Live.updated {q : Console} (h : Live a u x g d) (hit : (lists u z x.2.1 d).valid q) :
    q.1.2 = z ∧ Ready a u (x.1,q.1.1,q.2) := by
  obtain ⟨⟨eq,same,_⟩,saved⟩ := hit
  have eq' : q.1.1 = x.2.1 := eq
  rw [eq']
  refine ⟨same,g,d,h.size,h.layout,?_⟩
  intro w
  exact saved.later ((later_entries (Front.Refines.refl u) z w).indirect
    (h.layout.points h.size u z))

end GMP.Hues.Private
