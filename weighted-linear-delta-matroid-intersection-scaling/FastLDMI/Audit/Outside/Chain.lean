import FastLDMI.Audit.Outside.Replay

/-! A synchronous stack of lines, with the same success flag at every
level. A terminal stop either has no unconsumed input or receives the
first successful unit. The only values crossing the interface are the
actual output messages and reports. -/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I K D P Q : Type} [LinearOrder I] [Field K]
    {α : Cable I P} {β : Cable I Q} {u : Chip I K α β}
    {M : Station.Inbox I K}

variable {r : Rig I K D α} {xs : List α.Wire} {s : r.State}
    {a : Spool.Bill I} {win : Bool} {snap : Sheet (r.tower M)}

def Brief : {P : Type} → {α : Cable I P} → Rig I K D α → Prop
  | _,_,.finish => True
  | _,_,.layer c _ t => Short c ∧ Brief t

inductive Run (M : Station.Inbox I K) :
    {P : Type} → {α : Cable I P} → (r : Rig I K D α) → r.State →
    List α.Wire → Bool → Result r.Reports → Prop
  | cold : Run M (.finish) () [] false ⟨(),offload⟩
  | hot : Run M (.finish) () [()] true ⟨(),offload⟩
  | layer {P Q : Type} {α : Cable I P} {β : Cable I Q}
      {u : Chip I K α β} {l : Receipt I K D β.Wire} {r : Rig I K D β}
      {s x xs ys w v z} :
      Line u M s xs ys w v → Run M r x ys w z →
      Run M (.layer u l r) (s,x) xs w
        ⟨(v.value,z.value),prepareStage+v.cost+z.cost⟩

theorem execute (b : Brief r)
    (h : Scalar.Causal (r.tower M) s xs win a snap) :
    ∃ z, Run M r s xs win z ∧ z.value = r.collect M snap ∧ z.cost ≤ r.fee M snap := by
  induction r generalizing a with
  | finish =>
    change EndTrace s xs win a at h
    cases h
    · exact ⟨_,.cold,rfl,le_rfl⟩
    exact ⟨_,.hot,rfl,le_rfl⟩
  | layer u l r ih =>
    change Scalar.Causal (.layer (u.driver M) (r.tower M)) s xs win a snap at h
    rw [Scalar.Causal] at h
    rw [Brief] at b
    obtain ⟨ys,p,q,d,c,rfl⟩ := h
    obtain ⟨v,i,e,f⟩ := line_ok b.1 d
    obtain ⟨z,j,w,k⟩ := ih b.2 c
    refine ⟨_,.layer i j,?_,?_⟩
    · exact Prod.ext e w
    exact Nat.add_le_add (Nat.add_le_add_left f _) k

theorem plays (b : Brief r) {p : Result r.Reports} (h : r.Plays M s xs win p) :
    ∃ z, Run M r s xs win z ∧ z.value = p.value ∧ z.cost ≤ p.cost := by
  obtain ⟨_,_,q,rfl⟩ := h
  exact execute b q

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
