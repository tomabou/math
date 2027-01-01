import FastLDMI.Global.Cache.Fund

/-! # Charges for unchanged matrices and principal pivot transformations -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout Passage Lineup
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}

variable {stream : Feed.Stream (Plan V W K) W K}
variable {q₀ : Device V W} {U₀ Z₀ : Matrix W W K}
variable {R₃ : Register V W K} {F₃ : Matrix W V K}
variable {x₀ x₁ : Memory V W K}
    {q₁ : Device V W}
variable {f : Shift V W K}

def daily (q : Device V W) (β R H : ℕ) :=
  bill q β R H 0 + (2*unitRate q β R*impulse q.c q.base) *
    ((Depot.level (univ : Finset V)+6)*Fintype.card V)

def rider (q : Device V W) (β R a : ℕ) :=
  2*unitRate q β R*impulse q.c a

def toll (q : Device V W) (β R a N : ℕ) :=
  (2*unitRate q β R*heavyRate q.c q.base) * (Depot.level (univ : Finset V)+1) +
  rider q β R a * (4*N^3)

theorem light_bill (s : Scene P T L N H) (t : Scene Q T' M N H)
    (e : Retained ∅ univ T T' keep)
    (p : ∀ i, Path.Loss 4 (Path.path univ T i) (Path.path univ T' i))
    (q : Device V W) (β R u : ℕ) :
    stipend q β R (H+N) u ∅ T keep ≤ daily q β R (H+N) + u := by
  have h := Seek.cap_move e s.view t.view p
  have b := Nat.mul_le_mul_left (2*unitRate q β R*impulse q.c q.base) h
  simp only [stipend,daily,bill,Payout.allowance,card_empty,mul_zero,zero_add]
  nlinarith only [b]

theorem reduced (e : Retained D univ T T' keep)
    (s : Scene P T L N H) (t : Scene Q T' M N H)
    (p : Path.Transfer N δ D T T') :
    N^2 * dropped D keep T + (Meter.value N (N^2) δ univ T').toNat ≤
      N^2 * Fintype.card V + 4*N^3*D.card + (Meter.value N (N^2) δ univ T).toNat := by
  have w := Seek.cap_pivot e s.view t.view p
  apply Int.ofNat_le.mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg (Meter.value_nonneg ..)]
  norm_num
  omega

theorem pivot_bill (s : Scene P T L N H) (t : Scene Q T' M N H)
    (e : Retained D univ T T' keep) (p : Path.Transfer N δ D T T')
    (q : Device V W) (a β R u : ℕ) (r : q.base = a*N) :
    stipend q β R (H+N) u D T keep +
        rider q β R a * (Meter.value N (N^2) δ univ T').toNat ≤
      daily q β R (H+N) + u + toll q β R a N * D.card +
        rider q β R a * (Meter.value N (N^2) δ univ T).toNat := by
  have h := reduced e s t p
  have b := Nat.mul_le_mul_left (rider q β R a) h
  have g : 2*unitRate q β R*impulse q.c q.base = rider q β R a * N^2 := by
    rw [r,rider,impulse,impulse];ring
  simp only [stipend,daily,bill,Payout.allowance,toll,mul_add,← mul_assoc,g]
  nlinarith only [b,Nat.zero_le (rider q β R a * N^2 * Fintype.card V)]

end
end FastLDMI.Global.Cache
