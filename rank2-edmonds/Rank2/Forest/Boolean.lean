import Rank2.Forest.Label

/-! Reading all outcomes of a family of charged flag tests into
the finite control of a program fragment. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run

variable {A : Wire} {I K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {w h : ℕ}
    {p : Code A Flag} {e : Bool} {q : I → Code A Flag} {f : I → Bool}

def Flow.readFlag (p : Code A Flag) : Select A Bool :=
  .branch p (.label true) (.label false)

theorem read_flag (hp : Meets (p.run (height g) x) e w h) :
    Selects g (.readFlag p) x (fun v => v = e) (w+1) h := by
  unfold Flow.readFlag
  refine (Selects.branch (v := 0) (b := h) hp ?_).weaken le_rfl (max_le le_rfl le_rfl)
  cases e <;> exact Selects.label rfl

variable [Fintype I]

def Flow.readFlags (q : I → Code A Flag) : Select A (I → Bool) :=
  Flow.collect fun i => readFlag (q i)

theorem read_flags (hp : ∀ i, Meets ((q i).run (height g) x) (f i) w h) :
    Selects g (.readFlags q) x (fun y => y = f) (Fintype.card I*(w+1)) h := by
  have he := Selects.collect (F := fun i => Flow.readFlag (q i))
    (U := fun i y => y = f i) (v := fun _ => w+1) (fun i => read_flag (hp i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  exact he.change fun _ h => funext h

end Rank2.Forest
