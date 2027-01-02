import NR15.Firth.Visit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Firth

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}

open NR53.Phys.Bands NR53.Phys.Reader.Collect NR53.Branched.Reduce NR53.Branched.Rescan.Period
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Contacts.Remap NR53.Branched.Refill
variable {f g : Replace.Packet F} {μ : Fin n → Prop} {Q : ℕ} {grid : Grid F}


variable {b₀ : ℕ}
set_option quotPrecheck false
local notation "raw₀" => prior n z x
local notation "cuts₀" => (pressed n z x).2.2.1

structure Opened (n d b₀ R N H : ℕ) (z : Cabinet F) (x : Tableau F) : Prop where
  dim : d ≤ n
  room : Bar.Room n d b₀ R N H
  fits : Bar.Count n N 0 z
  lit : ReadShape n d z x
  pages : ReaderReady n z (prior n z x).1 (prior n z x).2
  high : Stature n (colors n x.1.2.1) (2*(b₀+1)) R (slips z)
  trace : Reduce.Peel.Trace n (slips z) (prior n z x).2
  replay : ∃ (β : Spin.Structure (Fin n)), ∃ q B, Replayed β q (prior n z x).1 (pressed n z x).2.1 B

variable (v₀ : Opened n d b₀ R N H z x)
include v₀

theorem Opened.funded : Bar.PaidRead n d N H 0 z x := by
  have s := v₀.lit
  have q := v₀.room
  have l := q.wide
  have y := v₀.pages
  have r := v₀.fits
  have i := Bar.allowance s y v₀.high v₀.trace (by omega) q.floor q.setup q.rank q.tall r.depth
  exact ⟨⟨_,y,(s.opening y).trans (Bar.opening (by omega) q.rank r.clips r.depth),
     i,Bar.costs ..⟩,Bar.price s y (by omega) q.rank,
     Nat.cast_le.mpr ((show n ≤ N by omega).trans (Bar.charged ..))⟩

theorem Opened.depth (μ : Fin n → Prop) :
    Hull.HeightBound (boundPacket n (raw₀).2) cuts₀ μ H := by
  have y := Stature.bounded (Stature.normalized v₀.high v₀.trace)
  have u := Canvas.open_input v₀.pages.valid
  have g : Hull.HeightBound (boundPacket n (raw₀).2) cuts₀ μ (4*(2*(b₀+1))+5+R) := by
    letI : NeZero (stageJob n (raw₀).1 (raw₀).2).width := inferInstanceAs (NeZero n)
    exact visits u y μ
  intro i
  exact (g i).trans v₀.room.tall

theorem Opened.space : Hull.Space n d N H (boundPacket n (raw₀).2) cuts₀ := by
  have c := v₀.pages.count
  have a : (cuts₀).1 ≤ 4*(Bands.rowSet n x.1.2.1).card+2 := v₀.pages.valid.result.2
  rw [v₀.lit.rows] at a
  have b := v₀.room.rank
  have e := v₀.room.wide
  have y := v₀.room.floor
  have p := v₀.room.tall
  refine ⟨by omega,v₀.dim,by omega,by omega,by omega,by omega,?_⟩
  exact c.trans (by omega)


end NR15.Firth
