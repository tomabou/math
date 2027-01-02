import NR53.SkylarkOffset
import NR53.SkylarkFixed

/-! Each changed key and each changed member calls the old price index only a constant number of times. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {a₁ a₂ : Filing} {g₁ g₂ : Log.Book} {d : Reserve.Shelf} {A : Finset (Fin n)}

section
variable {a₇ b₇ : X → PriceIndex} {p₇ : X → PriceClock} {i₇ : X → ℕ}

theorem fixed_nextIntercept (a : Fixed F a₇) (b : Fixed F b₇)
    (p : Fixed F p₇) (k : Fixed F i₇) :
    Fixed F (fun x => nextIntercept (a₇ x) (b₇ x) (p₇ x) (i₇ x)) :=
  (fixed_groupPrice a p k).minus (p.fst.scale (fixed_groupSlope b k))

theorem fixed_nextResidual (a : Fixed F a₇) (b : Fixed F b₇)
    (p : Fixed F p₇) (i : Fixed F i₇) :
    Fixed F (fun x => nextResidual (a₇ x) (b₇ x) (p₇ x) (i₇ x)) :=
  (fixed_readQuote a p i).minus
    (fixed_signedAt i (b.fst.fst.get i) (fixed_groupPrice a p (b.fst.fst.get i)))

abbrev QuoteJob := (PriceIndex × PriceIndex) × PriceClock × ℕ × Ids

def shiftedClock (v : QuoteJob) := tickClock v.2.1 v.2.2.1
def stepPrice (v : QuoteJob) := rezone v.1.1 v.1.2 (shiftedClock v) v.2.2.2
def stepWork (v : QuoteJob) := 3*v.2.2.2.1 + 1

theorem fixed_shiftedClock {v : X → QuoteJob} (x : Fixed F v) :
    Fixed F (fun i => shiftedClock (v i)) :=
  fixed_tickClock x.snd.fst x.snd.snd.fst

end

/-! One code initializes no dense vectors on a price update. Both overwrites are charged from the one edit list. -/
set_option maxHeartbeats 880000 in
theorem price_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F QuoteJob PriceClock) (C : ℕ), ∀ v,
      (p.run v).1 = stepPrice v ∧ (p.run v).2 ≤ C*(v.2.2.2.1+1) := by
  let T := fun v : QuoteJob => (stepWork v:ℝ)
  have h : Budget T := fun v => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have l (v : QuoteJob) : (v.2.2.2.1:ℝ) ≤ T v := Nat.cast_le.mpr (by unfold stepWork; omega)
  have z := Paid.input (F:=F) (a:=id (α:=QuoteJob)) (T:=T)
  have a := paid_stamps z.fst.fst.fst.fst z.fst.snd.fst.fst z.snd.snd.snd h l
  have g := (fixed_shiftedClock (Fixed.var (F:=F) (X:=QuoteJob))).paid
    (id (α:=QuoteJob)) h
  have r := Fixed.var (F:=F) (X:=QuoteJob × ℕ)
  have k := fixed_shiftedClock r.fst
  have e := paid_overWrite (u:=fun v : QuoteJob => nextIntercept v.1.1 v.1.2 (shiftedClock v))
    g.snd.fst a.fst h (U:=fun _ => 1) (fun _ => le_rfl)
    (fun v => by
      rw [mul_one]
      exact Nat.cast_le.mpr ((stamps_le v.1.1.1.1 v.1.2.1.1 v.2.2.2).trans (Nat.le_succ _)))
    ((fixed_nextIntercept r.fst.fst.fst r.fst.fst.snd k r.snd).paid _ (fun _ => le_rfl))
  have f := paid_overWrite (u:=fun v : QuoteJob => nextResidual v.1.1 v.1.2 (shiftedClock v))
    g.snd.snd z.snd.snd.snd h (U:=fun _ => 1) (fun _ => le_rfl)
    (fun v => by rw [mul_one]; exact l v)
    ((fixed_nextResidual r.fst.fst.fst r.fst.fst.snd k r.snd).paid _ (fun _ => le_rfl))
  have out : Paid F (id (α:=QuoteJob)) stepPrice T := g.fst.pair (e.pair f)
  obtain ⟨p,C,b⟩ := out
  refine ⟨p,C*3,fun v => ⟨(b v).1,?_⟩⟩
  have y : (p.run v).2 ≤ C*stepWork v := by
    exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*(stepWork v:ℝ) from (b v).2)
  rw [Nat.mul_assoc]
  exact y.trans (Nat.mul_le_mul_left _ (by unfold stepWork;omega))

end NR53.Front.Look.ScanEnv
