import NR15.Spine.Core

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spine


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {S Z : Type} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs}

theorem prep (p : Port.Entries F δ) (a : Engine.Launch t x n) :
    Initial t (t.read x) (p.start t x) n :=
  ⟨p.first _ _ a.trimmed, p.sorted _ _ a.trimmed, a.tiny, a.past, a.clear, p.monochrome _ _ a.trimmed⟩

theorem back (p : Port.Entries F δ) (a : Ended t V u) :
    Station.Trimmed t (p.finish t u) (span t) ∧
    (t.read (p.finish t u)).live = V.live ∧
    ∃ C, Prefix t.array.matrix t.charge V (t.read (p.finish t u)) C := by
  obtain ⟨W,S₀,C,y,h,b⟩ := a
  obtain ⟨v,w⟩ := p.last _ _ _ _ y
  rw [w]
  exact ⟨v,h,C,b⟩

theorem run {r : Loop F S Z} (p : Port.Entries F δ) (a : r.Works n) :
    Runs (r.via p) n where
  factor := a.factor
  begins _ _ g := a.begins _ _ _ (prep p g)
  follows := a.follows
  holds := a.holds
  complete _ _ g h := back p (a.ends _ _ g h)

theorem unit_le (t : Stage F) (h : d ≤ k) :
    Mid.unit δ d t ≤ Mid.unit δ k t :=
  mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast logs_pos t) h) (by positivity)

theorem fee_le (t : Stage F) (h : d ≤ k) (m : ℕ) :
    fee δ d t m ≤ fee δ k t m :=
  mul_le_mul_of_nonneg_right (unit_le t h) (Nat.cast_nonneg _)

theorem budget_le (t : Stage F) (h : d ≤ k) (n f : ℕ) :
    budget δ d 0 0 t ≤ budget δ k n f t := by
  apply mul_le_mul (unit_le t h) _ (Nat.cast_nonneg _) (by unfold Mid.unit; positivity)
  rw [Nat.cast_le]
  unfold Engine.capacity spanCap
  gcongr <;> omega

namespace Loop
variable (r : Loop F S Z)

structure Job where
  t : Stage F
  s : S
  good : r.valid t s

structure Final extends Job r where
  done : ¬r.wide t s

def input (t : Stage F) (s : S) := Engine.packet t (r.pack s)

structure Funded (δ : ℝ) (d n q : ℕ) : Prop extends r.Works n where
  kickoff : Paced F (fun i : Begin F n => Engine.packet i.t i.u)
    (fun i => r.pack (r.start i.t i.u)) (fun i => budget δ d 0 0 i.t) (fun i => i.t.limit q)
  advance : Paced F (fun i : Job r => r.input i.t i.s)
    (fun i => r.pack (r.run i.t i.s)) (fun i => fee δ d i.t (r.fuel i.t i.s))
    (fun i => i.t.limit q)
  landing : Paced F (fun i : Final r => r.input i.t i.s)
    (fun i => r.finish i.t i.s) (fun i => budget δ d 0 0 i.t) (fun i => i.t.limit q)

end Loop


end NR15.Spine
