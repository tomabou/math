import FastLDMI.Global.Passage.Config

/-! # Certified cover for a retiring positive chain -/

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

theorem Segment.backward (s : Segment q₀.c R₀ P b S right)
    (g : Adequate q₀ K β R) (h : depth b.toNode ≤ R*q₀.base)
    (F : Matrix W V K) :
    let A := Tape.table F P.mat
    let l := along false R₀ (b::S)
    let B := Tape.table (result l F) P.mat
    (Tape.cover q₀.seed q₀.ω q₀.base q₀.bits q₀.tags
      (b.scope.image q₀.c.d.real) l A Aᵀ).Ensures (· = (B,Bᵀ))
      (tariff q₀ β R (b::S) b.scope R₀) := by
  have small : (along false R₀ (b::S)).length ≤ 2^q₀.bits := by
    rw [Strip.along,List.length_map]
    exact s.length.trans (g.extent _).2.2
  have y := (s.twin.charge (S:=q₀.c.bands) (M:=q₀.base) (a:=volume q₀.c.γ b.scope)).2
  simp only [Delivery.mass,Finder.Inventory.weighted,List.map_reverse,List.sum_reverse] at y
  have z := s.allow
  rw [show Delivery.mass (along true R₀ (b::S)) = Delivery.mass (along false R₀ (b::S)) from y] at z
  have r := Tape.cover_ok g.config g.menu (s.ready h).2 (s.domain false) z small
    (rfl : (Tape.table F P.mat)ᵀ = _)
  rw [Tape.corresponds (s.linear false)] at r
  apply r.mono
  unfold tariff Tape.invoice
  rw [← mul_assoc]
  apply le_trans _ (Nat.le_add_right ..)
  exact Nat.mul_le_mul (by unfold unitRate Tape.premium;omega)
    (Nat.add_le_add_left (s.accrued _).2 _)

def retire (q₀ : Device V W) (b : Entry V W K) (S : Script V W K)
    (x : Cot.Physical V W K) := do
  let c ← Pulse.ref b.scope
  let y ← marks q₀.ω q₀.c.d c
  let l ← Pulse.cons b S
  let r ← Pulse.fst x
  let z ← Pulse.snd x
  let A ← Pulse.fst z
  let B ← Pulse.snd z
  let t ← withdraw r l
  let u ← Tape.cover q₀.seed q₀.ω q₀.base q₀.bits q₀.tags y t A B
  Pulse.join r u

def charge (q₀ : Device V W) (β R : ℕ) (b : Entry V W K) (S : Script V W K)
    (R₀ : Register V W K) :=
  300*(q₀.ω.len+1) + tariff q₀ β R (b::S) b.scope R₀

theorem retire_ok (s : Segment q₀.c R₀ P b S right)
    (g : Adequate q₀ K β R) (h : depth b.toNode ≤ R*q₀.base)
    (z : Sweep false q₀.c q₀.ω solver P keep (b::S) R₀ F₀ R₁ F₁)
    (r : Runnable q₀.c (b::S)) (p : ClearKeys keep (b::S)) :
    (retire q₀ b S (Cot.display P R₀ F₀)).Ensures
      (· = Cot.display P R₁ F₁) (charge q₀ β R b S R₀) := by
  rw [z.constant,remove z r p (stages s.first s.live s.link)]
  have k := s.backward g h F₀
  unfold retire
  apply Ensures.mono
  · apply after_time (n:=1) le_rfl
    apply Pulse.fixed (marks_val g.basis _ _) (marks_time ..)
    apply after_time (n:=5) le_rfl
    iterate 4 apply after_time (n:=2) le_rfl
    apply Pulse.fixed (withdraw_val r s.lookup) (withdraw_time ..)
    apply Pulse.fixed k.1 k.2
    exact ⟨rfl,le_rfl⟩
  have := s.length.trans (g.extent _).1
  simp only [charge,Pulse.join]
  omega

end
end FastLDMI.Global.Passage
