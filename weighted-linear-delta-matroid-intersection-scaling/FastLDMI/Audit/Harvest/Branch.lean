import FastLDMI.Audit.Harvest.Core

namespace FastLDMI.Audit.HarvestTrace
open Steps
noncomputable section

variable {A B C : Type}

def test (x : Bool) {f g : Unit → Pulse A} (u : ∀ i, Replay (f i)) (v : ∀ i, Replay (g i)) :
    Replay (Pulse.test x f g) :=
  ⟨Evaluation.cond ⟨x,[.load]⟩ (fun i => (u i).act) (fun i => (v i).act),by
    cases x
    · exact ⟨(v ()).ok.1, by simp [Evaluation.cond,(v ()).ok.2,Pulse.test_time]; omega⟩
    · exact ⟨(u ()).ok.1, by simp [Evaluation.cond,(u ()).ok.2,Pulse.test_time]; omega⟩⟩

def option (x : Option A) {f : Unit → Pulse B} {g : A → Pulse B}
    (u : ∀ i, Replay (f i)) (v : ∀ i, Replay (g i)) : Replay (Pulse.cases x f g) :=
  ⟨Evaluation.option ⟨x,[]⟩ (fun i => (u i).act) (fun i => (v i).act),by
    cases x with
    | none => exact ⟨(u ()).ok.1, by simp [Evaluation.option,(u ()).ok.2,Pulse.cases]; omega⟩
    | some a => exact ⟨(v a).ok.1, by simp [Evaluation.option,(v a).ok.2,Pulse.cases]; omega⟩⟩

def view (x : A ⊕ B) {f : A → Pulse C} {g : B → Pulse C}
    (u : ∀ i, Replay (f i)) (v : ∀ i, Replay (g i)) : Replay (Pulse.view x f g) :=
  ⟨Evaluation.either ⟨x,[]⟩ (fun i => (u i).act) (fun i => (v i).act),by
    cases x with
    | inl a => exact ⟨(u a).ok.1, by simp [Evaluation.either,(u a).ok.2,Pulse.view]; omega⟩
    | inr b => exact ⟨(v b).ok.1, by simp [Evaluation.either,(v b).ok.2,Pulse.view]; omega⟩⟩

def branch {p : Pulse Bool} {P : Prop} {h : p.val ↔ P} {f : P → Pulse A} {g : ¬P → Pulse A}
    (b : Replay p) (u : ∀ z, Replay (f z)) (v : ∀ z, Replay (g z)) : Replay (Pulse.branch p h f g) :=
  let e : b.act.value ↔ P := b.ok.1.symm ▸ h
  let z := if a : b.act.value then (u (e.mp a)).act else (v (mt e.mpr a)).act
  ⟨⟨z.value,b.act.events ++ [.store,.load,.branch] ++ z.events⟩,by
    by_cases a : b.act.value
    · have j := Pulse.branch_yes (p:=p) (ok:=h) (l:=f) (r:=g) (e.mp a)
      simp only [Evaluation.Emits,z,dif_pos a,j.1,j.2,(u (e.mp a)).ok.1,
        (u (e.mp a)).ok.2,b.ok.2,List.length_append,List.length_cons,List.length_nil]
      trivial
    · have j := Pulse.branch_no (p:=p) (ok:=h) (l:=f) (r:=g) (mt e.mpr a)
      simp only [Evaluation.Emits,z,dif_neg a,j.1,j.2,(v (mt e.mpr a)).ok.1,
        (v (mt e.mpr a)).ok.2,b.ok.2,List.length_append,List.length_cons,List.length_nil]
      trivial⟩

end
end FastLDMI.Audit.HarvestTrace
