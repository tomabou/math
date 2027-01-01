import FastLDMI.Global.Passage.Down

/-! # Block solver parameters, destination masks and the per-segment charge -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Passage
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout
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

structure Device (V W : Type) where
  c : Settings V W
  ω : Axis W
  seed : MM.Seed
  base : ℕ
  bits : ℕ
  tags : List Delivery.Tag

structure Adequate (q : Device V W) (K : Type) [Field K] (β R : ℕ) : Prop where
  basis : Stock q.c.γ q.c.d
  config : Delivery.Config q.seed K q.ω (Redo.slots 1) q.base 1 β (q.c.γ+150) R q.c.bands
  menu : Delivery.Menu q.c.bands q.tags
  size : q.c.v.len ≤ q.ω.len
  levels : q.c.v.len ≤ 2^q.bits

def unitRate (q : Device V W) (β R : ℕ) :=
  Tape.premium β (q.c.γ+150) R q.bits

def tariff (q : Device V W) (β R : ℕ) (S : Script V W K) (C : Finset V)
    (R₀ : Register V W K) :=
  unitRate q β R * (q.base^2*(1+volume q.c.γ C) +
    tally (debit q.c q.base R₀) S) + tally (stamp q.ω q.c.γ) S

def marks (ω : Axis W) (d : Depot.Grid V W) (C : Finset V) :=
  Pulse.mask ω fun w => do
    let i ← Pulse.read d.owner w
    let j ← Pulse.read d.real i
    let t ← Pulse.equal ω j w
    Pulse.test t (fun _ => Pulse.bit C i) (fun _ => Pulse.ref false)

theorem marks_val (g : Stock γ d) (C : Finset V) (ω : Axis W) :
    (marks ω d C).val = C.image d.real := by
  ext w;rw [marks,mask_val,Axis.mem_bits]
  simp only [bind_val,Pulse.read,Pulse.equal,test_val,bit,ref_val,decide_eq_true_eq]
  constructor
  · split
    · intro t;exact mem_image.mpr ⟨_,of_decide_eq_true t,by assumption⟩
    simp
  intro p
  obtain ⟨i,y,rfl⟩ := mem_image.mp p
  simp [g.back i,y]

theorem marks_time (d : Depot.Grid V W) (C : Finset V) (ω : Axis W) :
    (marks ω d C).time ≤ 4+ω.len*21 := by
  unfold marks
  apply mask_le (n:=17)
  intro w
  simp only [bind_time,Pulse.read,Pulse.equal,test_time,bit,ref_time]
  split <;> decide

variable {q₀ : Device V W}

theorem Adequate.extent (g : Adequate q₀ K β R) (C : Finset V) :
    C.card ≤ q₀.ω.len ∧ C.card ≤ q₀.base^2 ∧ C.card ≤ 2^q₀.bits := by
  have u := (card_le_univ C).trans q₀.c.v.length_eq.symm.le
  exact ⟨u.trans g.size,u.trans (g.size.trans g.config.small),u.trans g.levels⟩

theorem Segment.length (s : Segment c₀ R₀ P b S right) :
    (b::S).length ≤ b.scope.card :=
  (pairs s.first s.live s.link).2.1.trans (pairs s.first s.live s.link).1

theorem Segment.low (s : Segment c₀ R₀ P b S right) :
    b.scope.card ≤ volume c₀.γ b.scope :=
  (Nat.le_mul_of_pos_left _ (by omega : 0 < 6*c₀.γ+5)).trans (volume_floor ..)

end
end FastLDMI.Global.Passage
