import Rank2.Prime.VoltTable

/-! One weighted search enforces all wedges in the consistent prefix. -/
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
variable {p q τ σ : Fin m → Fin m}
variable {μ : Fin m → ℕ}
namespace Voltage
open Two
variable {f r : Fin m → K} {c : K}
variable {S : Set (Fin m)}
open scoped Classical


def query (E : Supply d m) (n : ℕ) :=
  Code.seq (adapted d m n) (E.weight .unit)

def check (E : Supply d m) (n : ℕ) : Test d m :=
  dispatch E.o (query E n) (fun i j k => triple i j k) (pass E.o)

theorem query_ok (ha : Available E T true) (hr : Ready g h z W)
    (ht : (2:K) = 0) (ho : Order W o σ τ μ) (hw : Standard W)
    (hs : Straight W) (he : ExactOn W (radii W p) f (past μ n)) :
    Executes T g h 3 (query E n) ((((z,W),p,q),σ,τ),f)
      (BoolMM.Found (Rule.unit.Bad (units W (radii W p) f (past μ n)))) := by
  have hc := adapted_ok (T:=T) hr ht ho f p q n
  have hh := hr.raised T 2
  have hl : Ready g (T.horizon 2 h) z (units W (radii W p) f (past μ n)) :=
    ⟨hh.tiny,hh.alphabet,hc.low.2⟩
  have hg := ha.weighted hl (unitStd hw ht) (unitStraight hs hw)
    (r := .unit) (unitized ht hw he)
  rw [Executes,show T.limit 3 = T.limit 2 + T.limit 1 from T.limit_add 2 1,
    show T.horizon 3 h = T.horizon 1 (T.horizon 2 h) from T.horizon_add 2 1 h]
  exact (Yields.seq hc hg).weaken le_rfl (max_le (T.wide ..) le_rfl)

theorem check_ok (ha : Available E T true) (hr : Ready g h z W)
    (ht : (2:K) = 0) (ho : Order W o σ τ μ) (hw : Standard W) (hf : Full W)
    (hm : Magnitude W (radii W p) c) (hs : Straight W) (he : ExactOn W (radii W p) f (past μ n)) :
    Executes T g h 8 (check E n) ((((z,W),p,q),σ,τ),f) (Check W 5 (WedgesOn W (past μ n))) := by
  apply dispatch_ok (n := 1) E.o (low hr ht f p q σ τ) (query_ok ha hr ht ho hw hs he)
  · intro i j k hb
    obtain ⟨_,_,_,hn,_,_,hh⟩ := (unitBad ht hm hw).mp hb
    exact three i j k (by decide) (fun _ h hi hj hk =>
      hh ((h.silent hw).first_zero hi hj hk (hf.lock hw hn)))
  intro h
  apply accept
  intro i j k hi hj hk hn e g
  exact not_not.mp (fun h' => h i j k ((unitBad ht hm hw).mpr ⟨hi,hj,hk,hn,e,g,h'⟩))

end Voltage

end Scan

end Rank2.Prime
