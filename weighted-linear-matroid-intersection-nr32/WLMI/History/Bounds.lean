import WLMI.History.Inputs
import WLMI.WeightBits.Execution

/-!
# Quantitative bound on the actual setup and rational body

The size of the arithmetic input, operation count and the largest
local nonlinear charge give an explicit polynomial bound. This is a
reduction theorem for arbitrary programs. To deduce strong polynomiality
one must still bound the local charges of the chosen algorithm.
-/
noncomputable section
namespace WLMI.History
open Twin WeightBits Setup

variable {k b t d r n : ℕ} {x y : V}

theorem FieldAt.inside (hx : FieldAt d b x) (h : Inside y x) : FieldAt d b y := by
  induction h with
  | here => exact hx
  | fst _ ih => cases hx with | prod h _ => exact ih h
  | snd _ ih => cases hx with | prod _ h => exact ih h
  | full _ ih => cases hx with | full h => exact ih h
  | left _ ih => cases hx with | left h => exact ih h
  | right _ ih => cases hx with | right h => exact ih h
  | stack he _ ih => cases hx with | stack h => exact ih (h _ he)
  | array i _ ih => cases hx with | array h => exact ih (h i)

/-- All four numerical sorts, under arbitrary nesting in a runtime value. -/
structure Fits (b : ℕ) (x : V) : Prop extends Scalars b x where
  scalar : ∀ {q : ℚ}, Inside (.field q) x → WeightBits.Height q b

theorem fits {k : ℕ} (s t : WeightBits.State k)
    (hs : Covered s.den s.bound x) (ht : FieldAt t.den t.bound x)
    (h : s.bound ≤ b) (g : t.bound ≤ b) : Fits b x where
  toScalars := (hs.mono h).scalars s.pos (s.small.trans (Nat.pow_le_pow_right (by decide) h))
  scalar hi := (((ht.inside hi).scalar).height t.pos t.small).mono g

def RecordedBits (j : Journal V) (b : ℕ) : Prop :=
  (∀ e ∈ j.events, Fits b e.2 ∧ Fits b (e.1.apply e.2)) ∧ Fits b j.erase.eval.1

theorem recorded {c : Twin.Tree} (s t : WeightBits.State k)
    (hs : Covered s.den s.bound x) (ht : FieldAt t.den t.bound x)
    (hc : Within k c) (hg : ∀ e ∈ (observe c x).events, operand e ≤ 2^k)
    (bs : s.bound + (c.schedule x).eval.2*(k+2) ≤ b)
    (bt : t.bound + (c.schedule x).eval.2*(k+2) ≤ b) :
    RecordedBits (observe c x) b := by
  have ha := static_of_within (numeric k) (fun _ h => h) hc
  have hf := static_of_within (fields k) (fun _ h => h) hc
  obtain ⟨u,hu,hr,ho⟩ := coverage (s:=s) ha hs hg
  obtain ⟨v,hv,hr',ho'⟩ := coverage (s:=t) hf ht
    (fun e he => field_local (a:=e.1) (x:=e.2) (hg e he))
  have bu := (WeightBits.Ext.growth hu).trans bs
  have bv := (WeightBits.Ext.growth hv).trans bt
  rw [RecordedBits, erase_observe]
  exact ⟨fun e he =>
    ⟨fits u v (hr e he).1 (hr' e he).1 bu bv, fits u v (hr e he).2 (hr' e he).2 bu bv⟩,
    fits u v ho ho' bu bv⟩

/-- Exponent for static parameters and setup registers. -/
def setupBound (b t k : ℕ) := b + k + t*(k+2)

/-- Exponent for every intermediate numerator, denominator and integer. -/
def bound (b t k : ℕ) := setupBound b t k + b + t*(setupBound b t k + 2)

theorem setup_le : setupBound b t k ≤ bound b t k := by unfold bound; omega

theorem parameter_le : k ≤ setupBound b t k := by unfold setupBound; omega

theorem bound_mono {u v : ℕ} (ht : t ≤ u) (hk : k ≤ v) : bound b t k ≤ bound b u v := by
  unfold bound setupBound
  gcongr

structure Charges (p : Compiler) (x : Input ℚ r n) (ξ : Tape p r n) (k : ℕ) : Prop where
  gen : SetupBits.Allowed k (SetupBits.history p (r,n))
  exec : ∀ e ∈ (body p x ξ).events, charge e.1 e.2 ≤ 2^k

structure Short (p : Compiler) (x : Input ℚ r n) (ξ : Tape p r n) (b : ℕ) : Prop where
  setup : ∀ a ∈ SetupBits.history p (r,n), a.peak ≤ 2^b
  draw : drawPeak (p.run (r,n)).1.1 ≤ 2^b
  code : Within b (p.run (r,n)).1.2
  trace : RecordedBits (body p x ξ) b

theorem trace_bound (p : Compiler) (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n)
    (hc : Charges p (input A B w) ξ k) (ht : (run p (input A B w) ξ).2 ≤ t) :
    Short p (input A B w) ξ (bound (inputBits A B w) t k) := by
  let z := inputBits A B w
  let l := setupBound z t k
  let c := (p.run (r,n)).1
  let X := input A B w
  let v : V := .prod (inputValue X) (c.1.load ξ)
  have hr : r ≤ 2^z :=
    (show r ≤ z by unfold z inputBits; omega).trans Nat.lt_two_pow_self.le
  have hn : n ≤ 2^z :=
    (show n ≤ z by unfold z inputBits; omega).trans Nat.lt_two_pow_self.le
  have hgen : (p.run (r,n)).2 ≤ t := by rw [body_cost] at ht; omega
  have hbody : (c.2.schedule v).eval.2 ≤ t := by
    rw [body_cost] at ht
    have h : (body p X ξ).erase.eval.2 ≤ t := by unfold X; omega
    rw [body, erase_observe] at h
    exact h
  obtain ⟨_,gs,gd,gc⟩ := SetupBits.compiler p hr hn hc.gen
  have hl : z+(p.run (r,n)).2*(k+2) ≤ l := Nat.add_le_add (Nat.le_add_right ..)
    (Nat.mul_le_mul_right _ hgen)
  have hb : l ≤ bound z t k := setup_le
  have hpow := Nat.pow_le_pow_right (n:=2) (by decide) (hl.trans hb)
  refine ⟨fun e he => (gs e he).trans hpow,gd.trans hpow,gc.mono (hl.trans hb),?_⟩
  apply recorded (x:=v) (c:=c.2) (WeightBits.initial l w) (start l A B)
    (start_good l A B w c.1 ξ) (start_fields l A B w c.1 ξ) (gc.mono hl)
  · intro e he
    exact max_le ((gc.mono hl).observed_peak v e he)
      ((hc.exec e he).trans (Nat.pow_le_pow_right (by decide) parameter_le))
  · apply Nat.add_le_add _ (Nat.mul_le_mul_right _ hbody)
    exact Nat.add_le_add_left (by unfold inputBits; omega) _
  · apply Nat.add_le_add _ (Nat.mul_le_mul_right _ hbody)
    exact Nat.add_le_add_left (by unfold inputBits; omega) _

end WLMI.History
