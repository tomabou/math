import NR15.WP.Sound

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow
abbrev Hub (F : Type) := Bool × Reply F
abbrev Channel (F Z : Type) := Port (Z × Hub F) (Msg F)

def answerAt (a : Z × Hub F) (x : Msg F) := a.2.1 = true ∧ WP.done a.2.2 = x
def transducer (F : Type) [Field F] [DecidableEq F] (p : Source.Params) (B : ℕ) :
    Channel F Unit := Port.view (sink (Source.act F p B) real)
  (fun x => (p,x.2))

def stage (c : Channel F Z) (d : Act Y (Msg F)) : Channel F (Y × Z) :=
  (c.layer d real).view (fun a => (a.1.1,a.1.2,a.2))

theorem stage_laws {c : Channel F Z} {d : Act Y (Msg F)}
    (h : c.Laws) : (stage c d).Laws :=
  h.layer.view _

def Apply (p : Source.Params) (r : Reply F) (m : Msg F) : Hub F :=
  (decide (op m = 6),Source.altered ((p,false,r),m))

structure Relay (c : Channel F Z) (conf : Source.Params) (z : Z) : Prop where
  laws : c.Laws
  send : ∀ r m, real m = true → relay m = true → c (z,false,r) [m] (z,Apply conf r m) 0

variable {B : ℕ} {c : Channel F Z} {conf : Source.Params} {z : Z} {m₀ : Msg F}

theorem Relay.front {d : Act Y (Msg F)} {y : Y} (h : Relay c conf z)
    (u : ∀ m, relay m = true → d y (some m) m y 0) :
    Relay (stage c d) conf (y,z) := by
  refine ⟨stage_laws h.laws,?_⟩
  intro r m re t
  exact Port.pass (u m t) re (h.send r m re t)

theorem transducer_relay : Relay (transducer F conf B) conf () := by
  refine ⟨(sink_laws).view _,?_⟩
  intro r m re t
  have e : op m ≠ 4 := of_decide_eq_true (Bool.and_eq_true_iff.mp t).1
  have u : Source.act F conf B (conf,false,r) (some m) (WP.blank F) (conf,Apply conf r m) 0 := by
    refine ⟨rfl,WP.blank F,?_,rfl⟩
    change Source.update ((conf,false,r),m) = _
    unfold Source.update
    rw [ite_eq_right (show Source.needed ((conf,false,r),m) ≠ true by
      simp [Source.needed,e])]
    rfl
  exact Play.next u (Play.done _)

end NR15.WP
