import Rank2.SymbolRun.Inspect
import Rank2.Normal.Cost
import Rank2.RationalExp.Bits

/-! Translate the candidate into the restricted language of elementary
operations. This uses the explicit coordinate system of the generator. -/
set_option autoImplicit false
namespace Rank2.Synth
open Audit Rank2.Normal Run

variable {n p m d w b : ℕ} {K : Type} [Field K] [DecidableEq K] {full : Bool}

def ports (n p m : ℕ) : Sources (Data n p m) (size n p m) :=
  fun i => fetch ((coords n p m).symm i)

def deliver (t : Candidate n p m) : Solver n p m := emit t (ports n p m)

theorem simple (t : Candidate n p m) : Simple (2+n+p+m) (deliver t) :=
  emit_simple t _ fun _ => fetch_simple _

theorem path_bound {B : Wire} (t : Tree B d) (h : K → ℕ) (v : Fin d → K) :
    (t.run h v).work ≤ t.depth := by
  induction t with
  | ret => exact le_rfl
  | literal c q ih =>
    rw [Tree.run,Tree.depth]
    exact Nat.add_le_add_left (ih _) _
  | binary o i j q ih =>
    rw [Tree.run,Tree.depth]
    exact Nat.add_le_add_left (ih _) _
  | split i q r hq hr =>
    rw [Tree.run,Tree.depth]
    simp only [Run.bind,Run.step]
    by_cases hv : v i = 0 <;> simp only [decide_eq_true_eq,hv,↓reduceIte]
    · exact Nat.add_le_add_left ((hq v).trans (le_max_left ..)) _
    · exact Nat.add_le_add_left ((hr v).trans (le_max_right ..)) _

theorem ready_ports (a : Data n p m K) (h : K → ℕ) :
    Ready h (ports n p m) a (dataRegs n p m (entriesOf a 0)) := by
  intro i
  simpa only [ports,entriesOf,dataRegs,dite_eq_left i.isLt,Fin.eta] using
    fetch_ok h a ((coords n p m).symm i)

theorem delivered (t : Candidate n p m) (a : Data n p m K) (h : K → ℕ) :
    let r := t.run h (dataRegs n p m (entriesOf a 0))
    Meets ((deliver t).run h a) (decode r.val) (budget t.depth m) r.peak :=
  (emit_ok t (ready_ports a h)).weaken (budget_mono (path_bound t h _)) le_rfl

theorem correct {t : Candidate n p m} (ht : Approved full t b)
    (a : Data n p m K) (h : K → ℕ) :
    let R := (deliver t).run h a
    R.val.1 = Pencil.rank a (Support.all m) ∧ R.work ≤ budget t.depth m ∧
      (full = true → Pencil.Optimal a R.val.2 ∧ Pencil.Witness a R.val.1 R.val.2 ∧ Pencil.First a R.val.2) := by
  obtain ⟨he,hw⟩ := Code.run_same (deliver t) h (fun _ => 0) a
  obtain ⟨hr,hc,_⟩ := delivered t a (fun _ => 0)
  have hx := admitted ht (entriesOf a 0)
  rw [post_iff,recover] at hx
  dsimp only
  rw [he,hw,hr]
  exact ⟨hx.1,hc,hx.2⟩

theorem short {t : Candidate n p m} (ht : Approved full t b)
    (a : Data n p m ℚ) :
    ((deliver t).run bits a).peak ≤ (inputLength a + 1)*b + 2 := by
  apply (delivered t a bits).2.2.trans
  exact admitted_zero ht (entriesOf a 0) bits _ (fun _ hs => fraction_bits hs)

end Rank2.Synth
