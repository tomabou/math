import WLMI.NumberHeight.Cells

/-! # A typed check on every nonlinear operand of a search expression -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace WLMI.NumberHeight
open Height PivotBits Design WeightBits
open ThreadBits (Poly)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N a b i j k m : ℕ}
  {X Y Z : Ty} {s : Fin N → K} {w : Design.Name → ℕ} {h : 0 < N}
  {p : Expr X Y} {q : Expr Y Z}

def CheckOp (g : Gauge K) (N b : ℕ) :
    {X Y : Ty} → Op X Y → X.val K N → Prop
  | _,_,.mul,x => (x.1:ℕ) ≤ 2^b
  | _,_,.kmul,x => Size g b x.1
  | _,_,.kinv,x => Size g b x
  | _,_,.times,x => RealHeight x.2 b
  | _,_,.recip,x => RealHeight x b
  | _,_,_,_ => True

theorem larger {x : ℝ} (hx : RealHeight x i) (h : i ≤ j) : RealHeight x j := by
  obtain ⟨r,hq,hb⟩ := hx
  exact ⟨r,hq,hb.mono h⟩

theorem CheckOp.mono {x : X.val K N} {o : Op X Y} (u : CheckOp g N i o x) (e : i ≤ j) :
    CheckOp g N j o x := by
  cases o <;> simp only [CheckOp] at u ⊢
  all_goals first
    | trivial
    | exact Nat.le_trans u (Nat.pow_le_pow_right (by decide : 0 < 2) e)
    | exact u.mono e
    | exact larger u e

def Inspect (g : Gauge K) (h : 0 < N) (s : Fin N → K) (w : Design.Name → ℕ) (b : ℕ) :
    {X Y : Ty} → Expr X Y → X.val K N → Prop
  | _,_,.atom o,x => CheckOp g N b o x
  | _,_,.localGate _,_ => False
  | _,_,.slot _,_ | _,_,.size,_ | _,_,.alphabet,_ => True
  | _,_,.seq a z,x => Inspect g h s w b a x ∧ Inspect g h s w b z (a.eval h s w x)
  | _,_,.pair a z,x => Inspect g h s w b a x ∧ Inspect g h s w b z x
  | _,_,.ite c a z,x => Inspect g h s w b c x ∧ Inspect g h s w b a x ∧ Inspect g h s w b z x
  | _,_,.read a z,x => Inspect g h s w b a x ∧ Inspect g h s w b z x
  | _,_,.table a,x => ∀ t : Fin N, Inspect g h s w b a (x,t.val)
  | _,_,.loop a z,x => Inspect g h s w b a x ∧ ∀ t, t < N →
      Inspect g h s w b z (x,t,iterate (fun i y => z.eval h s w (x,i,y)) (a.eval h s w x) t)

theorem Inspect.mono {x : X.val K N} (u : Inspect g h s w i p x) (e : i ≤ j) :
    Inspect g h s w j p x := by
  induction p with
  | atom o => exact CheckOp.mono u e
  | localGate | slot | size | alphabet => exact u
  | seq a b ia ib | pair a b ia ib | read a b ia ib =>
    rw [Inspect] at u ⊢; exact ⟨ia u.1,ib u.2⟩
  | ite c a b ic ia ib =>
    rw [Inspect] at u ⊢; exact ⟨ic u.1,ia u.2.1,ib u.2.2⟩
  | table a ia => exact fun t => ia (u t)
  | loop a z ia iz =>
    rw [Inspect] at u ⊢; exact ⟨ia u.1,fun t ht => iz (u.2 t ht)⟩

def Estimate (p : Expr X Y) (f : ℕ → ℕ) :=
  ∀ {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N i : ℕ}
    {s : Fin N → K} {w : Design.Name → ℕ} (h : 0 < N), Limits g s w i →
    ∀ x : X.val K N, Fits g N i X x →
    Inspect g h s w (f i) p x ∧ Fits g N (f i) Y (p.eval h s w x)

def Tame (p : Expr X Y) := ∃ f, Poly f ∧ Estimate p f

theorem Tame.take (u : Tame p) : ∃ f, Poly f ∧ (∀ i, i ≤ f i) ∧ Estimate p f := by
  obtain ⟨f,hf,hu⟩ := u
  refine ⟨fun i => max i (f i),ThreadBits.Poly.id.sup hf,fun _ => le_max_left ..,?_⟩
  intro K _ _ g N i s w h e x hx
  obtain ⟨ha,hb⟩ := hu h e x hx
  exact ⟨ha.mono (le_max_right ..),hb.mono (le_max_right ..)⟩

end WLMI.NumberHeight
