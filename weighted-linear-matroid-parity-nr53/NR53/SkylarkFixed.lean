import NR53.SkylarkRead

/-! The clock, rate lookup, and price lookup compile to scalar operations, including the two group tests. -/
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

variable {a₇ : X → PriceIndex} {p₇ : X → PriceClock} {i₇ k₇ : X → ℕ}
  {v₇ : X → ℤ}

theorem fixed_groupSlope (a : Fixed F a₇) (k : Fixed F k₇) :
    Fixed F (fun x => groupSlope (a₇ x) (k₇ x)) :=
  (Log.fixed_member a.snd k).branch (.int (-1))
    ((Log.fixed_member a.snd (fixed_alternative a.fst k)).branch (.int 1) (.int 0))

theorem fixed_signedAt (i : Fixed F i₇) (k : Fixed F k₇) (v : Fixed F v₇) :
    Fixed F (fun x => signedAt (i₇ x) (k₇ x) (v₇ x)) :=
  Fixed.by_test (i.eq k) v ((Fixed.int 0).minus v)

theorem fixed_axisSlope (a : Fixed F a₇) (i : Fixed F i₇) :
    Fixed F (fun x => axisSlope (a₇ x) (i₇ x)) :=
  fixed_signedAt i (a.fst.fst.get i) (fixed_groupSlope a (a.fst.fst.get i))

theorem fixed_groupPrice (a : Fixed F a₇) (p : Fixed F p₇) (k : Fixed F k₇) :
    Fixed F (fun x => groupPrice (a₇ x) (p₇ x) (k₇ x)) :=
  (p.snd.fst.get k).plus (p.fst.scale (fixed_groupSlope a k))

theorem fixed_readQuote (a : Fixed F a₇) (p : Fixed F p₇) (i : Fixed F i₇) :
    Fixed F (fun x => readQuote (a₇ x) (p₇ x) (i₇ x)) :=
  (p.snd.snd.get i).plus
    (fixed_signedAt i (a.fst.fst.get i) (fixed_groupPrice a p (a.fst.fst.get i)))

theorem fixed_setClock {u₇ : X → Mem ℤ} (v : Fixed F u₇) :
    Fixed F (fun x => setClock (u₇ x)) :=
  (Fixed.num 0).pair ((Fixed.int 0).empty.pair v)

theorem fixed_tickClock (p : Fixed F p₇) (k : Fixed F k₇) :
    Fixed F (fun x => tickClock (p₇ x) (k₇ x)) :=
  (p.fst.inc k).pair p.snd

end NR53.Front.Look.ScanEnv
