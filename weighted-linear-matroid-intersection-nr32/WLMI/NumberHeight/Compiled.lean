import WLMI.NumberHeight.Cycle

/-! # Every typed search estimate applies to the actual compiled expression -/
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace WLMI.NumberHeight
open Height PivotBits Design WeightBits
open ThreadBits (Poly)
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {N a b i j k m : ℕ}
  {X Y Z : Ty} {s : Fin N → K} {w : Design.Name → ℕ} {h : 0 < N}
  {p : Expr X Y} {q : Expr Y Z}
open History
open Twin (tree instruction)
open ThreadBits (Machine Laws)
variable {C : Machine K} {o : Op X Y} {ι : Design.Name → Fin k} {z : Fin k → ℕ}

theorem execution (L : Laws C) (h : 0 < N) (ι : Design.Name → Fin k)
    (z : Fin k → ℕ) (s : Fin N → K) (b : ℕ) (p : Expr X Y) : Executed C h ι z s b p := by
  induction p with
  | atom o =>
    intro x hx
    change C.safe _ (.seq (.atom .snd) (.atom _)) _
    apply C.seq (C.free rfl)
    rw [C.out_snd]
    exact CheckOp.realize L hx
  | localGate =>
    intro x hx
    exact False.elim hx
  | slot | size | alphabet => exact fun _ _ => C.free rfl
  | seq p q ip iq =>
    intro x hx
    rw [Inspect] at hx
    change C.safe _ (.seq (.pair (.atom .fst) (code K h ι p)) (code K h ι q)) _
    apply C.seq (C.pair (C.free rfl) (ip x hx.1))
    rw [C.out_pair,C.out_fst,evaluated]
    exact iq _ hx.2
  | pair p q ip iq =>
    intro x hx
    rw [Inspect] at hx
    exact C.pair (ip x hx.1) (iq x hx.2)
  | ite c p q ic ip iq =>
    intro x hx
    rw [Inspect] at hx
    exact C.branch (ic x hx.1) (ip x hx.2.1) (iq x hx.2.2)
  | read p q ip iq =>
    intro x hx
    rw [Inspect] at hx
    apply C.seq
    · exact C.pair (ip x hx.1) (C.seq (iq x hx.2) (C.free rfl))
    · exact C.free rfl
  | table p ip => exact ip.table
  | loop p d ip id => exact Executed.cycle L ip id

theorem Tame.executed (u : Tame p) : ∃ f, ThreadBits.Poly f ∧
    ∀ {K : Type} [Field K] [DecidableEq K] (C : Machine K), Laws C →
      ∀ {N i k} (h : 0 < N) (ι : Design.Name → Fin k) (z : Fin k → ℕ)
      (s : Fin N → K), Limits C.g s (fun a => z (ι a)) i →
      ∀ x : X.val K N, Fits C.g N i X x →
        C.safe (f i) (code K h ι p) (encode (X:=X) C s z x) ∧
        Fits C.g N (f i) Y (p.eval h s (fun a => z (ι a)) x) := by
  obtain ⟨f,hf,u⟩ := u
  refine ⟨f,hf,?_⟩
  intro K _ _ C L N i k h ι z s e x hx
  obtain ⟨v,r⟩ := u h e x hx
  exact ⟨execution L h ι z s _ p x v,r⟩

end WLMI.NumberHeight
