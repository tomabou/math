import FastLDMI.Blocking.Pipe.Tier.LitePressLaws

/-! Each finite pull of a layer has an actual run with precisely the same output queue and the intended short notes. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
open Flow
noncomputable section

variable {I K D P Q R J : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
   {L₀ W₀ W cap n m t u : ℕ} {p : Driver I P Q R} {s : R} {g : P → R}
   {cache cache' : Finset I} {xs us : List P} {ys zs : List Q}
   {win hard : Bool} {bill : Spool.Bill I} {e₀ : Pulse I Q} {recpt : Receipt I K D Q}
   {r : R} {v₀ : Q} {d₀ : P}
   {a b c₀ cost fuel n₀ : ℕ} {v : Tower I Q J} {τ : Tower I P R}

variable {X T U Z : Type} {C E C₁ E₁ : Finset I}
    {code : Flow.Controller L₀ W₀ p} {mat : I → I → K} {area : Domain I}
    {inbox : Station.Inbox I K}

variable {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {hw : Realizes area mat code dev} {label : Receipt I K D β.Wire}
    {x y z : dev.State} {as' bs' : List α.Wire} {cs' : List β.Wire}
    {f₀ : Pulse I β.Wire}

variable {script : Flow.Script I K D L₀ W τ} {rig : Rig I K D α}
    {line : WiringPlan area mat L₀ W script rig}
    {child : Flow.Script I K D L₀ W v} {under : Rig I K D β}
    {evidence : WiringPlan area mat L₀ W child under}


variable {port : Port I K D} {T₀ : port.Table} {X₀ : rig.State} {Y₀ : under.State}

variable {evs : List (StageEvent I P Q R)} {last : Option R}
   {z₀ : α.Wire} {sheet : Sheet τ}

theorem some_of {y : Q} {b : Option β.Wire} {a : Option Q}
    (h : Option.Rel (β.rel C) a b) (v : a = some y) :
    ∃ x, b = some x ∧ β.rel C y x := by
  subst a
  cases h with
  | some q => exact ⟨_,rfl,q⟩

theorem press_row (hw : Realizes area mat code dev)
    (l : Loaded area mat inbox C) (a : hw.valid C C s x) (m : α.bundle C xs as')
    (t : Log p s xs ys win bill evs last) (c : bill.columns ⊆ C) :
    ReplayRow hw inbox C x as' ys win bill evs last := by
  induction t generalizing x as' with
  | @wait s fn j =>
    have w := hw.wait Subset.rfl l a j
    cases m
    have f : dev.driver inbox x = .need (fun z => (dev.take inbox x z).value.1) := by
      simp only [Chip.driver,materialize,w]
    refine ⟨_,_,_,.nil,.wait f,rfl,?_⟩
    have q : dev.pollFee inbox x = (code.look s).cost+dispatchTime := by
      unfold Chip.pollFee;rw [w]
    have e : dispatchTime ≤ 127*finalWait := by decide
    simp only [Chip.lineFee,Chip.lastFee,q,Flow.linePrice,Flow.closePrice,List.map_nil,
      List.sum_nil,zero_add]
    omega
  | receive j _ ih =>
    cases m with
    | cons z zz =>
      obtain ⟨g,e,v,k,r⟩ := use_input hw l a j z
      obtain ⟨_,_,_,h,b,n,y⟩ := (ih v zz (bill_parts c).2).recorded
      refine ⟨_,_,_,h,.receive e b,by simp only [List.flatMap_cons,k,n],?_⟩
      simp only [Chip.lineFee,Flow.linePrice,List.map_cons,List.sum_cons] at y ⊢
      omega
  | send j _ ih =>
    obtain ⟨f,z,e,v,h,k,r⟩ := use_output hw l a j (bill_parts c).1
    obtain ⟨ys,_,_,d,g,n,y⟩ := (ih v m (bill_parts c).2).recorded
    rw [Cable.linked h]
    refine ⟨_,_,_,?_,.send e g,by simp only [List.flatMap_cons,k,n],?_⟩
    · rw [←optPush_eq,←optPush_eq]
      exact bundle_push h.2.2 Subset.rfl d
    simp only [Chip.lineFee,Flow.linePrice,List.map_cons,List.sum_cons] at y ⊢
    omega
  | hit j o =>
    obtain ⟨f,z,e,_,h,k,r⟩ := use_output hw l a j c
    obtain ⟨i,y,v⟩ := some_of h.2.2 o
    cases m
    rw [Cable.linked h]
    refine ⟨_,_,_,.cons v .nil,.hit e y,by simp only [List.flatMap_cons,List.flatMap_nil,k],?_⟩
    simp only [Chip.lineFee,Chip.lastFee,Flow.linePrice,Flow.closePrice,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil]
    omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

