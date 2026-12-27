import WLMI.PivotBits.ObservePhase
import WLMI.Blocking.RoundsCost

/-! # Verified histories across price-adjustment phase boundaries -/
noncomputable section
namespace WLMI.PivotBits
open WLMI.Model WLMI.LV
variable {K X : Type} [Field K] [DecidableEq K] {b : ℕ}

/-- No success or probability condition is required in this rule. -/
theorem all_iterations {P : X → Prop} {c : X → Bool} (A : Build K c b)
    (p : Jet K X X) (step : ∀ x, P x → ∀ u : p.Space, P (p.run x u).1)
    (m : ℕ) (x : X) (h : P x) :
    ∀ u : (Jet.iterate A p m).Space, P ((Jet.iterate A p m).run x u).1 := by
  induction m generalizing x with
  | zero =>
    intro u
    exact h
  | succ m ih =>
    rw [Jet.iterate]
    rintro ⟨u,v,w⟩
    cases hc : c x with
    | true =>
      simp only [Jet.branch,Jet.run,Cmd.run,addCost,(A.spec x).1,hc,ite_true]
      exact h
    | false =>
      simp only [Jet.branch,Jet.run,Cmd.run,addCost,(A.spec x).1,hc,Bool.false_eq_true,ite_false]
      exact ih _ (step x h v) w

private theorem relay {Y : Type} (p : Jet K X Y) (q : Jet K (X × Y) X)
    (P : X → Prop) (hq : ∀ z, P z.1 → ∀ v, P (q.run z v).1)
    (x : X) (h : P x) (v : (p.carry.link q).Space) :
    P ((p.carry.link q).run x v).1 := by
  rcases v with ⟨a,b⟩
  exact hq (x,(p.run x a).1) h b

private theorem retain {Y Z V : Type} {t c : ℕ} {f : X → Y} {g : X × Z → V}
    (a : Build K f t) (p : Cmd K Y Z) (e : Build K g c) (x : X)
    (P : V → Prop) (h : P (g (x,(p.run (f x)).1))) :
    let u := Cmd.seq (.pair (.atom .copy) (.seq a.program p)) e.program
    P (u.run x).1 := by
  simp only [Cmd.run,addCost,(a.spec x).1,(e.spec _).1]
  exact h

namespace Wide
open WLMI.Panel WLMI.Rounds WLMI.Height
variable {n d k h l N j χ : ℕ} {w : Base K n d} {α : Weave.Good K l}
    (W : Menu.Supply n d k h l χ) (G : Three.Gear n N h j)

def SafeData (w : Base K n d) (α : Weave.Good K l) (k : ℕ) (u : Data K n d l) :=
  u.1 = α.val ∧ Saved w k u.2.2.2.1 u.2.2.2.2

theorem after_safe (u : Blend K n d l) (hv : SafeData w α k u.1)
    (v : (after (K:=K) W).Space) :
    SafeData w α k ((after W).run u v).1 := by
  have hb := menu_safe (Layer.top n (n+n)) W (branch u v) hv.2 α hv.1
  exact retain branchCode (Menu.program W (Layer.top n (n+n))) outputCode (u,v)
    (SafeData w α k) ⟨hv.1,hb⟩

theorem process_safe (u : Data K n d l) (hv : SafeData w α k u)
    (v : (process (K:=K) W G).Space) : SafeData w α k ((process W G).run u v).1 := by
  exact relay ((Portal.run (K:=K) G d l).input openingCode) (after W)
    (SafeData w α k) (after_safe W) u hv v

theorem rounds_all (m : ℕ) (u : Data K n d l) (hv : SafeData w α k u)
    (v : (Rounds.iterate (K:=K) W G m).Space) :
    SafeData w α k ((Rounds.iterate W G m).run u v).1 :=
  all_iterations test (process W G) (process_safe W G) m u hv v

theorem heights (m : ℕ) (u : Data K n d l) (hu : u.1 = α.val) (hs : Space u.2.2.2.1 u.2.2.2.2)
    (v : (Rounds.iterate (K:=K) W G m).Space)
    {g : Gauge K} (hb : Joint g (BaseCells u.2.2.2.1) b) :
    let y := ((Rounds.iterate W G m).run u v).1
    Joint g (BaseCells y.2.2.2.1) (b+d*stepCost g (chartCost g n d b)) := by
  have h : SafeData u.2.2.2.1 α k u := ⟨hu,fresh_saved hs⟩
  obtain ⟨p,hp,_,ht⟩ := (rounds_all W G m u h v).2.2
  let y := ((Rounds.iterate W G m).run u v).1
  have ha := (ht.factors hb).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right (stepCost g (chartCost g n d b)) hp) b)
  apply ha.sub
  intro x hx
  cases hx with
  | x i j => exact .x i j
  | y f j => exact .y f j

end Wide
end WLMI.PivotBits
