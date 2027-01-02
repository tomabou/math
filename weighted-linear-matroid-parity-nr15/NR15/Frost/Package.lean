import NR15.Frost.Photo

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}
variable {T : ι → ℝ} {f₀ : ι → Mem Bool} {c₀ c₁ : Cache F} {t₀ : ℝ}
variable {u₀' u₁' : Dawn.Pack F} {p₀ p₁ : Pack F}
variable {a₁' a₂' : Bank.Input F} {y₀ y₁ : Dawn.Landing F}


def put (a : Bank.Input F) (z : Cabinet F) : Bank.Input F := ((a.1.1,z),a.2)

def openingJob (a : Bank.Input F) := Bank.job (put a (reset a.1.2))

def prepare (a : Bank.Input F) : Pack F :=
  (((Dawn.ready (openingJob a),(openingJob a).2),
    Journal.levels (Repair.printed a.1.2).1.1 a.1.2),cache a.1.2)

theorem started (a : Bank.Input F) (h : Snapshot z a.1.2) :
    Guard (Dawn.ready (Bank.job (put a z))) (prepare a).1.1.1 (prepare a).2 := by
  have u : (Dawn.ready (Bank.job (put a z))).1 = (prepare a).1.1.1.1 := by
    have g : z.1.1.2.2.2 = fun _ => 0 := h.zero
    simp only [prepare,openingJob,Bank.job,put,Crown.job,Dawn.ready,Dawn.lit,turn,
      Middle.focus,Middle.prices,Bank.plug,Repair.printed,reset,embed,
      show z.1.1.1.1.1 = a.1.2.1.1.1.1.1 from h.dims,
      show z.1.1.1.1.2.1 = a.1.2.1.1.1.1.2.1 from h.pin,h.bill,g] <;> rfl
  exact ⟨⟨u,h.dark⟩,h.deep⟩

def stowed (a : Bank.Input F) (p : Pack F) :=
  embed (unturn p.1.1.1 (openingJob a).1.2.2.1 (openingJob a).1.2.2.2) p.2

def close (a : Bank.Input F) (p : Pack F) : Dawn.Landing F :=
  (stowed a p,Dawn.reduce (stowed a p) p.1.2)

def RunOne : Run.Row (Bank.Input F) (Dawn.Landing F) := fun a b t =>
  ∃ p, Completed (prepare a) p t ∧ b = close a p ∧
    Tide.Safe (Repair.printed (Dawn.ready (openingJob a))) (openingJob a).2 ∧
    (Tide.price (Dawn.ready (openingJob a)) (openingJob a).2 : ℝ) ≤ t ∧
    ((Repair.printed a.1.2).1.1:ℝ) ≤ t ∧ ((Repair.printed p.1.1.1).1.1 : ℝ) ≤ t ∧ 1 ≤ t

theorem fixed_reset : Fixed F (reset (F:=F)) := by
  let v := Fixed.var (F:=F) (X:=Cabinet F)
  have l := v.fst.fst
  exact (((l.fst.pair (l.snd.fst.pair (l.snd.snd.fst.pair
    (Fixed.num 0).empty))).pair v.fst.snd).pair v.snd)

theorem fixed_cache : Fixed F (cache (F:=F)) := by unfold cache last; circuit
theorem fixed_embed : Fixed F (fun a : Cabinet F × Cache F => embed a.1 a.2) := by
  unfold embed; circuit


end NR15.Frost
