import Rank2.Prime.Fallback

/-! Composition of exposure, a shifted test and rollback of the resulting witness. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}

abbrev Coefficients (d m : ℕ) := Code (WeightInput d m) (Both Scalar Scalar)

def command (f : Coefficients d m) (k : Fin m) :
    Code (WeightInput d m) (Flash.Entry d m) :=
  .pair .fst (.pair .snd (.pair (.addr k) f))

def moved (d m : ℕ) : Code (Both (WeightInput d m) (Flash.Reply m)) (WeightInput d m) :=
  .pair (.seq .fst .fst) (.seq .snd .snd)

def travel (E : Supply d m) (f : Coefficients d m) (n : ℕ) (i j k : Fin m)
    (q : Task d m) : Task d m :=
  .keep (.seq (command f k) (Flash.run E.choose))
    (.seq (moved d m) (.seq q (fallback n k i j)))

variable {f : Coefficients d m} {Y : K → Prop}

theorem prepareMove (ha : Available E T true) (hr : Ready g h z W) (hw : Standard W)
    (hf : val f (z,W) = (a,b)) (hc : cap f ≤ 65536) (hd : ¬(a = 0 ∧ b = 0)) (k : Fin m) :
    ∃ t, Good W k t ∧ Detect t a b ∧
      Billed T g h 2 (.seq (command f k) (Flash.run E.choose)) (z,W) (t,shift W k t) := by
  have hp : Billed T g h 1 (command f k) (z,W) (z,W,k,a,b) := by
    apply Billed.static T hr.input
    · rw [command,val_pair,val_pair,val_pair,hf];rfl
    simp only [allowance,command,cap]
    omega
  obtain ⟨t,hs,ht,he⟩ := ha.move (hr.raised T 1) hw hp.low.2.2.2.1 hp.low.2.2.2.2 hd k
  exact ⟨t,hs,ht,hp.seq he⟩

theorem moved_ok (hr : Ready g h z W) (hl : Low g h (Flash.Reply m) (t,Z)) :
    Cost g (moved d m) ((z,W),t,Z) (z,Z) 0 h := by
  have ha := Cost.fst (D := Flash.Reply m) hr.input (t,Z)
  have hb := Cost.snd (A := WeightInput d m) (z,W) hl
  exact (ha.left.pair hb.right).weaken le_rfl (max_le le_rfl le_rfl)

theorem travel_ok {q : Task d m} (ha : Available E T true) (hr : Ready g h z W)
    (hw : Standard W) (hf : val f (z,W) = (a,b)) (hc : cap f ≤ 65536)
    (hd : ¬(a = 0 ∧ b = 0)) (hn : n < 5) (hl : 2 ≤ n)
    (hq : ∀ t, Good W k t → Detect t a b → Ready g (T.horizon 2 h) z (shift W k t) →
      Executes T g (T.horizon 2 h) L q (z,shift W k t) (Check (shift W k t) n (Y t)))
    (hu : ∀ t, Good W k t → Detect t a b → Y t →
      ∀ s, Mute W s → s i = true → s j = true → s k = true → False) :
    Executes T g h (2+(L+2)) (travel E f n i j k q) (z,W) (Check W (n+1) V) := by
  obtain ⟨t,hs,ht,he⟩ := prepareMove ha hr hw hf hc hd k
  have hr' := hr.raised T 2
  have hh : Ready g (T.horizon 2 h) z (shift W k t) := ⟨hr'.tiny,hr'.alphabet,he.low.2⟩
  apply (he.gives (R := fun u => u = (t,shift W k t)) rfl).keep
  rintro _ rfl _
  apply Executes.via (moved_ok hr' he.low)
  apply (hq t hs ht hh).seq
  intro r ha _
  exact fallback_ok hw hs.safe hn hl ha (hu t hs ht)

end Scan

end Rank2.Prime
