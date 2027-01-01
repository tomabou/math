import FastLDMI.Reef.Finish

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Reef
open Arms Dag TJ TJ.Cull Wave
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

variable [DecidableEq K]
open Dag.Scalar

variable {E : Type} {l t : List E} {d : E → Column I K} {f : E → Bool}
    {r : Note I K} {w : List (E × Note I K)} {e : E}
    {m a a' : ℕ} {s' z' : State I}

variable {a₀ : Cell E I K} {X Y : E → K} {q₀ : Label I K} {t₀ : Finset I}

variable {D F : Footer I K}


def bottom (b : Bool) (C : Board I K) (D : Footer I K) : List (Cell E I K) :=
  (if b then D.short else D.all).map (Cell.mk none C)

def all (b : Bool) (C : Board I K) (w : List (E × Note I K)) (D : Footer I K) :=
  deck b w ++ bottom b C D

theorem hush_bottom : Hush (score k ρ X) (bottom b C D) ↔
    QuietList ρ (if b then D.short else D.all) := Iff.trans
  (hush_map (g := fun a : Label I K => a.2.f.val ρ)
    (l := if b then D.short else D.all) (h := Cell.mk none C)
    (j₀ := score k ρ X) (fun _ => rfl)) Iff.rfl

theorem first_bottom : First (score k ρ X) a₀ (bottom b C D) ↔
    ∃ j, a₀ = ⟨none,C,j⟩ ∧ Leading ρ j (if b then D.short else D.all) := by
  rw [bottom,first_map (h := Cell.mk none C) (j₀ := score k ρ X)
    (g := fun a : Label I K => a.2.f.val ρ) (fun _ => rfl)]
  exact exists_congr fun _ => and_congr_right fun _ => leading

namespace End
variable (u : End C A k s T D)
include u

theorem sub : D.short.Sublist D.all := by cases u with | stop _ _ h => exact h.sub

theorem permit : Permit (cells A s) D.short := by
  cases u with | stop _ _ h => exact h.access.shrink h.sub

theorem quiet (x : Fits A s ρ) (w : QuietList ρ D.short) : QuietList ρ D.all := by
  cases u with
  | stop _ _ h =>
    exact (h.access.transfer x.eq).mpr ((h.quiet _ limit_allowed).mp
      (((h.access.shrink h.sub).transfer x.eq).mp w))

theorem leading (x : Fits A s ρ) (w : Leading ρ q₀ D.short) : Leading ρ q₀ D.all := by
  cases u with
  | stop _ _ h =>
    exact h.access.leading (fun _ m => (x.eq _ m).symm)
      (h.first _ limit_allowed _ ((h.access.shrink h.sub).leading x.eq w))

theorem running (x : On C A k ρ s.left s.rep) :
    ∃ S, Running (symbols C) ρ univ T S ∧ D.all = publish T S := by
  cases u with
  | stop _ e _ =>
    exact ⟨_,(e.correct x.paint x.fade).restore x.paint.upper x.fade,rfl⟩

theorem quiet_raw (x : On C A k ρ s.left s.rep) (q : QuietList ρ D.all) :
    ∀ t ∈ T, Refuted (symbols C) ρ univ t := by
  obtain ⟨_,a,m⟩ := u.running x
  exact a.exhaust (m ▸ q)

theorem lead_raw (x : On C A k ρ s.left s.rep) (q : Leading ρ q₀ D.all)
    (y : Replay (symbols C) q₀.2.stack ∅ 0 t₀ n) :
    let M := view (symbols C) ρ
    FirstPair (symbols C) ρ univ T q₀.1 ∧ Opt M univ (M q₀.1.1) (M q₀.1.2) t₀ ∧ n ≤ t₀.card := by
  obtain ⟨_,a,m⟩ := u.running x
  exact a.leading (m ▸ q) y

theorem effort (m : T.length ≤ Fintype.card I) :
    Dag.Work D.all ≤ 44 * Fintype.card I ∧ ∀ x ∈ D.all, x.2.stack.length ≤ 44 * Fintype.card I := by
  cases u with
  | stop w e h =>
    have g := (e.correct w.zero.paint w.zero.fade).publish
    have l := nodes_le w e
    exact ⟨g.2.1.trans (by omega),fun _ v => (g.2.2 _ v).trans (by omega)⟩

end End


end
end FastLDMI.Reef
