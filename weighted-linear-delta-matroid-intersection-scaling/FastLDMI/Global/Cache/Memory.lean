import FastLDMI.Global.Cache.Base

/-! # Stored program, catalog and both orientations of the physical table -/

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

abbrev Memory (V W K : Type) :=
  Script V W K × Book V K × Cot.Physical V W K

def image (P : Input V K) (S : Script V W K) (R : Register V W K)
    (F : Matrix W V K) : Memory V W K :=
  (S,Manual.written S,Cot.display P R F)

def amount (q : Device V W) (m : Memory V W K) :=
  tally (debit q.c q.base m.2.2.1) m.1

def Correct (q : Device V W) (P : Input V K) (T : Store V K) (x : Memory V W K) :=
  ∃ S R F, Whole q.c.v q.c.γ q.c.d univ T S ∧ Mounted q.c R F univ T ∧ x = image P S R F

structure Driver (q : Device V W) (solver : Solver K) (β R N H : ℕ) : Prop where
  ok : Adequate q K β R
  licensed : Licensed q.c q.ω solver
  depth : H+N ≤ R*q.base

structure Scene (P : Input V K) (T : Store V K) (L : Matrix V V K) (N H : ℕ) : Prop where
  good : Windowed.Good P
  view : Forest P (inside univ) T L
  tall : Meter.Cap N univ T H

def credit (q : Device V W) (H : ℕ) := impulse q.c q.base * ((H+1)*Fintype.card V)

theorem Correct.bounded {x : Memory V W K} (u : Correct q₀ P T x) (s : Scene P T L N H) :
    amount q₀ x ≤ credit q₀ (H+N) := by
  obtain ⟨_,R,_,a,_,rfl⟩ := u
  have g := Strip.debt_bound a s.view s.tall q₀.c q₀.base R
  rw [Finset.card_univ] at g
  exact g

def organize (q : Device V W) (T : Store V K) := do
  let all ← Pulse.mask q.c.v fun _ => ref true
  let S ← Manual.execute q.c.v q.ω q.c.d all T
  let w ← Manual.catalog q.c.v S
  Pulse.join S w

def program (q : Device V W) (T : Store V K) :=
  (Manual.execute q.c.v q.ω q.c.d univ T).val

theorem program_ok (g : Stock q₀.c.γ q₀.c.d) (w : Forest P (inside univ) T L) :
    Whole q₀.c.v q₀.c.γ q₀.c.d univ T (program q₀ T) :=
  (Manual.execute_ok _ _ g w).1

theorem organize_val (q : Device V W) (T : Store V K) :
    (organize q T).val = (program q T,Manual.written (program q T)) := by
  have e : (Pulse.mask q.c.v fun _ => ref true).val = univ := by
    ext;simp [mask_val]
  simp only [organize,bind_val,e,catalog_val,Pulse.join,program]

theorem organize_time (g : Stock q₀.c.γ q₀.c.d) (w : Forest P (inside univ) T L)
    (p : q₀.c.v.len ≤ q₀.ω.len) :
    (organize q₀ T).time ≤ 3000*(q₀.ω.len+1)^2 := by
  have e : (Pulse.mask q₀.c.v fun _ => ref true).val = univ := by
    ext;simp [mask_val]
  have t := mask_le q₀.c.v (p:=fun _ => ref true) (n:=1) (fun _ => le_rfl)
  have a := Manual.execute_ok q₀.c.v q₀.ω g w
  have b := catalog_time q₀.c.v (program q₀ T)
  have y := a.1.length w
  rw [Finset.card_univ,← q₀.c.v.length_eq] at y
  have a₀ := a.2
  rw [Finset.card_univ,← q₀.c.v.length_eq,Manual.rate] at a₀
  unfold program at b
  simp only [organize,bind_time,bind_val,e,Pulse.join]
  nlinarith only [p,a₀,b,t,y,Nat.pow_le_pow_left p 2,Nat.mul_le_mul_left q₀.ω.len p,
    Nat.zero_le q₀.ω.len,Nat.zero_le (q₀.ω.len^2)]

end
end FastLDMI.Global.Cache
