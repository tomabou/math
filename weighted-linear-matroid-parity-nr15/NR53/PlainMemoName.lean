import NR53.PlainRankBook

/-! An untouched active primary receives its own name in the tentative posting order. The proof applies before the scan has been completed. -/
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
variable {q : Reel F} {π : Plan} (y : Look w.peel.hubs (hopBack x) w.peel.parts)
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

theorem plain_lead (a : w.guide.active i₁)
    (c : ¬w.opening (w.parts.ofAxis i₁)) (t : w.OrdinaryStart i₁ u v₀ k)
    (m : w.Window ρ (ρ i₁) u.L) (h : ¬u.L.used i₁) :
    w.Leader (plain v₀ i₁).L (plain v₀ i₁).order i₁ i₁ := by
  obtain ⟨r,_,_⟩ := w.prefix_same t
  refine ⟨.inl rfl,?_,?_⟩
  · rw [w.former a c]
    simp [plain,Posted.add,Skew.axis]
  intro j p u₀
  rcases p with rfl|l
  · exact (lt_irrefl _ u₀).elim
  have b : u.L.used j := by rwa [← r]
  have e : (plain v₀ i₁).L.v j = u.L.v j := by
    simp only [plain,r];exact u.L.same h b
  rw [e]
  exact by_contra fun z => (m.possible b z).2.false

/-! All old references are stable. The new primary's old name resolves to the next position before the pass. -/
theorem plain_names (f : Function.Injective ρ) (a : w.guide.active i₁)
    (c : ¬w.opening (w.parts.ofAxis i₁)) (t : w.OrdinaryStart i₁ u v₀ k)
    (g : Delayed.Good V (w.eligible ρ Z₀ (ρ i₁)) w.fixedOld u)
    (m : w.Window ρ (ρ i₁) u.L) (h : w.Names ρ (ρ i₁) u names)
    (p : Delayed.Chain w.afterHubs L w.fixedOld u (plain v₀ i₁) b) :
    w.Names ρ (ρ i₁+1) (plain v₀ i₁) (store names (i₁.val+2) u.next) := by
  refine ⟨(store_other _ _ (by omega)).trans h.absent,
    (store_other _ _ (by omega)).trans h.source,?_⟩
  intro j e l
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|r
  · obtain ⟨k,p₀,y⟩ := h.first j e r
    obtain ⟨v,z⟩ := w.keep_time p g.fresh p₀
    refine ⟨k,v,(store_other _ _ ?_).trans (y.trans z.symm)⟩
    intro h
    exact r.ne (congrArg ρ (Fin.ext (by omega)))
  have q := f r
  subst j
  refine ⟨i₁,w.plain_lead a c t m (w.cut_unused a g),?_⟩
  rw [store_same]
  simp only [plain,Function.update_self,(w.prefix_same t).2.2]

end NR53.Front.Look
