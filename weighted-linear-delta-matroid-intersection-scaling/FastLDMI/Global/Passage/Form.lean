import FastLDMI.Global.Passage.Cover

/-! # Building one segment and applying the emitted stages -/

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
variable {q₀ : Device V W} {U₀ Z₀ : Matrix W W K}

def Formed (q : Device V W) (solver : Solver K) (P : Input V K)
    (S : Script V W K) (R₀ R₂ : Register V W K) (F₀ : Matrix W V K)
    (R₁ : Register V W K) (F₁ : Matrix W V K) :=
  let l := (along true R₀ S).reverse
  F₀ = result l F₁ ∧
    Feed.Trace (emitter q.c.v q.ω solver) (tally (stamp q.ω q.c.γ) S)
      (mail q.c.d P F₁ S).reverse R₁ l R₂

theorem Segment.forward (s : Segment q₀.c R₀ P b S right)
    (g : Adequate q₀ K β R) (h : depth b.toNode ≤ R*q₀.base)
    (r : Runnable q₀.c (b::S)) (t : Formed q₀ solver P (b::S) R₀ R₂ F₀ R₁ F₁) :
    let A := Tape.table F₁ P.mat
    (Tape.form q₀.seed q₀.ω q₀.base q₀.bits q₀.tags
      (b.scope.image q₀.c.d.real) (emitter q₀.c.v q₀.ω solver)
      (mail q₀.c.d P F₁ (b::S)).reverse R₁ A Aᵀ).Ensures
        (· = Cot.display P R₂ F₀) (tariff q₀ β R (b::S) b.scope R₀) := by
  have small : (along true R₀ (b::S)).reverse.length ≤ 2^q₀.bits := by
    rw [List.length_reverse,Strip.along,List.length_map]
    exact s.length.trans (g.extent _).2.2
  have y := s.allow
  have eq (l : Pack W K) : Delivery.mass l.reverse = Delivery.mass l := by
    simp [Delivery.mass,Finder.Inventory.weighted]
  rw [← eq] at y
  have z : Confined (along true R₀ (b::S)).reverse (b.scope.image q₀.c.d.real) :=
    fun _ p => s.domain true _ (List.mem_reverse.mp p)
  have u := (size_mail r (stages s.first s.live s.link) P F₁).trans_le
    (pairs s.first s.live s.link).1
  have f := Tape.form_ok g.config g.menu (s.ready h).1 z y small t.2
    (u.trans (g.extent _).2.1) (u.trans s.low) (rfl : (Tape.table F₁ P.mat)ᵀ = _)
  have l : ∀ z ∈ (along true R₀ (b::S)).reverse, Tape.Linear z :=
    fun _ p => s.linear true _ (List.mem_reverse.mp p)
  rw [Tape.corresponds l,← t.1] at f
  exact f.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (s.accrued _).1 _)) _)

def create (q₀ : Device V W) (solver : Solver K) (b : Entry V W K) (S : Script V W K)
    (x : Cot.Physical V W K) := do
  let c ← Pulse.ref b.scope
  let y ← marks q₀.ω q₀.c.d c
  let l ← Pulse.cons b S
  let r ← Pulse.fst x
  let z ← Pulse.snd x
  let A ← Pulse.fst z
  let B ← Pulse.snd z
  let t ← dispatch B l []
  Tape.form q₀.seed q₀.ω q₀.base q₀.bits q₀.tags y
    (emitter q₀.c.v q₀.ω solver) t r A B

theorem create_ok (s : Segment q₀.c R₀ P b S right)
    (g : Adequate q₀ K β R) (h : depth b.toNode ≤ R*q₀.base)
    (r : Runnable q₀.c (b::S)) (t : Formed q₀ solver P (b::S) R₀ R₂ F₀ R₁ F₁) :
    (create q₀ solver b S (Cot.display P R₁ F₁)).Ensures
      (· = Cot.display P R₂ F₀) (charge q₀ β R b S R₀) := by
  have k := s.forward g h r t
  have v := dispatch_ok r (stages s.first s.live s.link) P F₁ []
  rw [List.append_nil] at v
  unfold create
  apply Ensures.mono
  · apply after_time (n:=1) le_rfl
    apply Pulse.fixed (marks_val g.basis _ _) (marks_time ..)
    apply after_time (n:=5) le_rfl
    iterate 4 apply after_time (n:=2) le_rfl
    apply Pulse.fixed v.1 v.2
    exact k
  have := s.length.trans (g.extent _).1
  have := (pairs s.first s.live s.link).1.trans (g.extent _).1
  unfold charge
  omega

end
end FastLDMI.Global.Passage
