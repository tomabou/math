import NR53.BundleCloseFinish
import NR53.LadderTestBudget

/-! Count tests within a chain that may be followed by any subsequent part of the same scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}
open EchoCheck Skew.Hubs.Delayed
variable {q : Reel F} {π₀ : Alarm.Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Classical
variable {ρ' : Fin n → ℕ} {A : Posted F (Fin n)} {l : ℕ}
variable {u v₀ : Delayed.Desk F w.peel.Tops (Fin n)}
  {Z₀ : Fin n → Finset w.peel.Free} {i₁ : Fin n} {b : ℕ}
variable {β : ℕ} {s₁ : Reserve.Station F} {Q : Reserve.Index} {j₁ : Fin n}
open Matrix Wedge.Ladder
variable {L : Set (Fin n)} {V : w.afterHubs.Resolution} {N : ℕ}
  {f : Cursor F} {Y : Mem Bool}
open Skew.Hubs.EndTime
variable {old pins names : Mem ℕ} {k₁ : Fin n}
variable {B T : ℕ} {p₀ p₁ : Mem ℕ} {u₀ u₁ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {i₂ : Fin n} {v₁ v₂ : Delayed.Desk F w.peel.Tops (Fin n)}
  {k₂ r₂ t₂ : ℕ}
open OrderTree
variable {J α ω : ℕ} {S T₁ : Finset ℕ} {G G' : OrderTree.Log.Book} {σ : Fin n → Bool}
variable {C : Mem (ℕ × F)} {a₀ : Front.Data F} {m₀ : Stick F}
open Reserve.Splice
variable {extras : Mem ℕ} {M : Table F w.peel.Tops (Fin n)}
variable {tips : Mem ℕ} {g₀ : w.peel.Tops} {s₀ : Strip F}
variable {d₀ : Reserve.Dir} {j₀ : ℕ} {hd₀ : Reserve.Header}
variable {A' : Posted F (Fin n)} {M' : Table F w.peel.Tops (Fin n)}
  {raw : Reserve.Header} {d₁ : Reserve.Dir}
variable {p : Tablet F}
variable {pool₀ : Keys} {z₀ : Fin n → F} {link : Union.Links} {targets : Fin n → Prop}
variable {ids : Ids}
variable {pane : Reserve.Pane F} {bit : Bool}
variable {p' : Tablet F} {ds₀ ds₁ : Ids}
variable {b₁ : ℕ} {o : Office F} {Q' : Reserve.Index}
variable {pₐ : Reserve.Policy F} {a₁ a₂ : Agenda} {zₐ z_b : Reserve.Queue F}
  {b' r₀ : ℕ}
variable {Y₀ : Mem Bool} {r_b : Mem ℕ} {uₐ : Inbox} {sₐ : Sides}
  {yₐ y_b : Foyer F} {v₃ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {j₂ : ℕ}
variable {cert : Badge}
variable {f₀ f₁ : LineUp F} {ℓ₀ : ℕ} {m₁ : PriorityTree.Board}
  {M₁ : Log.Marks} {h₁ : Splice.Settings F}
variable {S' T' : Finset ℕ} {l₁ j₁' : ℕ}
variable {ag : Agenda} {grp : PriorityTree.Board}
variable {j₀' : Fin n} {m' : Hubs.Cell F (Fin n)}
variable {board : PriorityTree.Board}
variable {Sₐ : Reserve.Shifts F} {rₐ : Mem ℕ} {oₐ : Reserve.Log F}
variable {f₂ f₃ : Pause F}
variable {d₂ : ShiftSource F}
variable {ℓ : ℕ} {num : Scope.Plate F} {man : Manual F}
variable {y₁ y₂ : Mem Bool}
open Reserve.Bundle
variable {b₀ : Bundle.Directory} {t₃ r₃ k₃ j₃ : ℕ}
open Reserve.Head
variable {ptr : Head.Pointers} {M₀ : PriorityTree.Board} {z₂ : Reserve.Queue F}
variable {L' : Set (Fin n)} {s_b : Sides} {v₄ : Delayed.Desk F w.peel.Tops (Fin n)}
variable {top₀ : Mem ℕ} {lit₀ : Reserve.Index}
variable {a₃ t₄ k₄ : ℕ} {r₄ : Mem ℕ} {v₅ : Delayed.Desk F w.peel.Tops (Fin n)}

structure Checked (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free)
    (u v : Delayed.Desk F w.peel.Tops (Fin n)) (c : ℕ) : Prop where
  run : ∃ t, Delayed.Chain w.afterHubs Set.univ w.fixedOld u v t
  bound : ∀ {y : Delayed.Desk F w.peel.Tops (Fin n)} {t : ℕ},
    Delayed.Chain w.afterHubs Set.univ w.fixedOld v y t →
    w.testCount ρ Z y u.L + c ≤ w.testCount ρ Z y v.L

theorem Checked.free (p : Delayed.Chain w.afterHubs Set.univ w.fixedOld u v₀ k) :
    w.Checked ρ Z₀ u v₀ 0 :=
  ⟨⟨_,p⟩,fun _ => w.count_mono fun _ h => (p.kept h).1⟩

theorem Checked.trans (a : w.Checked ρ Z₀ u v₀ j₂) (c : w.Checked ρ Z₀ v₀ v₃ t₂) :
    w.Checked ρ Z₀ u v₃ (j₂+t₂) := by
  obtain ⟨_,e⟩ := a.run
  obtain ⟨_,f⟩ := c.run
  refine ⟨⟨_,e.trans f⟩,?_⟩
  intro z l p
  rw [← add_assoc]
  exact (Nat.add_le_add_right (a.bound (f.trans p)) _).trans (c.bound p)

theorem check_process (l : N ≤ n) (s : w.Stops ρ Z₀ N u b)
    (f : Delayed.Chain w.afterHubs (w.nextSet ρ Z₀ N) w.fixedOld u v₀ k)
    (p : w.Process (w.nextSet ρ Z₀ N) r_b v₀ v₃ t j₂) :
    w.Checked ρ Z₀ u v₃ j₂ := by
  refine ⟨⟨_,(f.trans (Process.chain w p)).mono (Set.subset_univ _)⟩,?_⟩
  intro y l' e
  exact (Nat.add_le_add_right (w.count_mono (fun _ h => (f.kept h).1)) _).trans
    (w.count_process l s f p e)

theorem check_rank (l : N < n) (s : w.Stops ρ Z₀ N u b)
    (f : Delayed.Chain w.afterHubs (w.eligible ρ Z₀ (N+1)) w.fixedOld u v₀ k)
    (p : w.Process (w.eligible ρ Z₀ (N+1)) r_b v₀ v₃ t j₂) :
    w.Checked ρ Z₀ u v₃ j₂ := by
  have e : w.nextSet ρ Z₀ N = w.eligible ρ Z₀ (N+1) := ite_eq_left l
  rw [← e] at f p
  exact w.check_process l.le s f p

/-! Recover the across-time potential inequality from an arbitrary checked trace of the sparse program. -/
theorem Checked.total (e : w.Checked ρ Z₀ v₀ v₃ j₂) :
    j₂ ≤ ∑ i, #(univ.filter (w.tested ρ Z₀ v₃ i)) :=
  ((Nat.le_add_left ..).trans (e.bound .nil)).trans (sum_le_sum_of_subset (filter_subset ..))

theorem checked_budget (g : Ranked w.guide ρ) (m : w.Timetable ρ Z₀)
    (f : Function.Injective ρ) (whole : w.Entire ρ Z₀ n u v₃ b t)
    (e : w.Checked ρ Z₀ v₀ v₃ j₂) :
    j₂ + y.testFund (w.nextOrder y v₃) ≤ w.testFund ρ + 12*ratePairs n x := by
  have z := sum_le_sum (s:=univ) fun i _ => w.test_row g m y whole f i
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← Finset.mul_sum] at z
  have h : j₂ + y.heldCount (w.nextOrder y v₃) ≤
      w.heldCount ρ + 2*fanWork x.1.1.1.1.1.2 (univ.filter (w.detour y v₃.L)) :=
    (Nat.add_le_add_right (e.total w) _).trans z
  have l := w.fan_detour y v₃.L
  have r := w.scan_payment g m y whole
  have u₀ : fanWork x.1.1.1.1.1.2 (univ.filter (w.expands y)) + y.coolCost =
      w.coolCost := w.hot_payment y univ
  unfold testFund
  omega

end NR53.Front.Look
