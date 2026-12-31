import NR53.RobinLeader
import NR53.LadderComplete

/-! The remaining closure preserves every previously chosen representative. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}
variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}
open Reserve.Strand
variable {D₀ D₁ : Reserve.Index} {d : Reserve.Shelf} {A : Finset (Fin n)}
  {f : Fin n → Fin n} {b₃ : Mem ℕ} {tables : Reserve.Strand.Routes}
variable {index : Reserve.Strand.Register} {A₁ : Finset (Fin n)} {f₁ : Fin n → Fin n}
variable {a₃ : Filing} {f₂ : Mem ℕ}
variable {top baseKey : Mem ℕ} {lit : Reserve.Index} {raw : Mem (Pile F)}
  {a₄ : Filing} {k₄ : ℕ} {j₀ : Fin n}
open Phys.Uncut Phys.Reader.Collect
variable {a₅ : Filing} {ζ : Pocket F} {M' D' E' : ℕ} {h : Opening c tips roots}
variable {side₀ : Bool} {g₂ : ℕ} {W : Mem ℕ} {i₂ : Fin n} {l₀ : ℕ}
variable {u₄ : Bundle.Directory} {g₄ : Log.Book} {side₁ : Bool} {B₄ : Finset (Fin n)}
  {t₇ : Filing} {handle : Reserve.Shelf}
variable {u₈ : SortedSides} {u₉ : SortedSides} {s₇ : Reserve.Shelf}
variable {k₅ k₆ k₇ M₀ M₁ M₂ i₄ : ℕ} {z₀ : Layers} {b₈ : SplitState}
variable {ρ₁ ρ₂ : Fin n → ℕ} {p₁ p₂ : Mem ℕ} {q₁ q₂ : Mem ℕ} {k₈ : Fin n}
  {j₁ j₂ : Fin n} {v₈ : Reserve.Shelf}
open Reserve.Borders
variable {x₀ : Cabinet F} {D₆ : ℕ} {i₆ j₆ k₆ : Fin n}
  {b₆ : Borders.Task F} {f₆ : Fin n → Fin n} {A₆ : Finset (Fin n)}
  {z₆ : Reserve.Shelf}
variable {a₆ : Kit F} {D₇ : ℕ} {o₆ : InOrder w x₀ D₆ a₆}
variable {j₇ : Fin n} {a₇ : Kit F} {b₇ : Borders.Board}
variable {bs : Borders.Lines} {a₈ : Kit F} {C₈ C₉ : ℕ}
variable {order₉ : Bins} {r₉ : w.Docket} {x₉ : Fin n} {N₉ D₉ : ℕ}
variable {κ₈ κ₉ : Mem ℕ} {ν : Fin n → ℕ} {ℓ₁ : ℕ}
variable {o₁ : Fin n} {a₁ : c.Place}

theorem Scanned.named (p : Scanned u s d₀ T t e j m l) :
    ∃ A, w.Names c.ρ n d₀ A ∧ w.Houses c.ρ n n A d₀ T c.β s.1.1 := by
  obtain ⟨z,_,_,_,_,_,_,r,q,_⟩ := p.history
  obtain ⟨k,o⟩ := q.whole
  have g := z.rest.labels
  rw [r.finish] at g
  refine ⟨z.names,⟨g.absent,g.source,?_⟩,q.house⟩
  intro i a e
  obtain ⟨j,z₀,t₀⟩ := g.first i a e
  obtain ⟨V,_⟩ := visible_resolution w.afterHubs
  obtain ⟨h,f⟩ := w.keep_time o.rest (w.state_at c.ranked c.schedule V o.stops).1.fresh z₀
  exact ⟨j,h,t₀.trans f.symm⟩

/-! Recover the new scalar code through the timestamp and inverse log. -/
def nameTime (s : Pause F) (k : ℕ) := nameAt s.1.1.1 s.1.1.2.1.2.2 k

def successorCode (s : Pause F) (k : ℕ) :=
  if k < 2 then k else backOn s.1.1.1 (nameTime s k) + 1

theorem Scanned.chosen_code (p : Scanned u s d₀ T t e j m l)
    (a : w.guide.active i) :
    ∃ z, w.Leader d₀.L d₀.order i z ∧
      nameTime s (i.val+2) = d₀.order z ∧ 1 < d₀.order z ∧
      backOn s.1.1.1 (d₀.order z) = z.val+1 ∧
      successorCode s (i.val+2) = z.val+2 := by
  obtain ⟨A,g,h⟩ := p.named
  obtain ⟨z,f,t⟩ := g.first i a (c.cutoff _ a)
  have d : nameTime s (i.val+2) = d₀.order z := by
    refine Eq.trans ?_ t
    unfold nameTime
    conv => lhs; arg 1; change ((s.1.1.1.1.1,s.1.1.1.1.2),s.1.1.1.2.1,s.1.1.1.2.2); rw [h.frontier]
    exact w.label_read h.labels h.mixed (.inr ⟨i,a,c.cutoff _ a,rfl⟩) _
  have b : backOn s.1.1.1 (d₀.order z) = z.val + 1 := by
    unfold backOn
    rw [h.frontier]
    exact Log.Mixed.back h.mixed (mem_filter.mpr ⟨mem_univ _,f.1⟩)
  refine ⟨z,f,d,w.splice_order h.mixed z f.1,b,?_⟩
  rw [successorCode,ite_eq_right (show ¬i.val+2 < 2 by omega),d,b]

/-! Two active axes are introduced in disjoint priority windows. -/
theorem Scanned.successor_inj (p : Scanned u s d₀ T t e j m l)
    (a : w.guide.active i) (b : w.guide.active i')
    (z : successorCode s (i.val+2) = successorCode s (i'.val+2)) : i = i' := by
  obtain ⟨k,h,_,_,_,v⟩ := p.chosen_code a
  obtain ⟨k',h',_,_,_,v'⟩ := p.chosen_code b
  rw [v,v'] at z
  have d : k = k' := Fin.ext (Nat.add_right_cancel z)
  subst k'
  obtain ⟨_,_,_,s₀⟩ := p.complete.1
  rcases lt_trichotomy (c.ρ i) (c.ρ i') with o|o|o
  · exact (w.distinct_repr c.ranked c.schedule s₀ a b h h' o).elim
  · exact c.inj o
  exact (w.distinct_repr c.ranked c.schedule s₀ b a h' h o).elim

/-! Unchanged active axes never require rewriting references to their representative. -/
section

include y in
theorem Scanned.unchanged_name (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (q : Log.Listed roots w.openingRoots)
    (e : ¬hit (c.changesAt s roots) i.val) (a : w.guide.active i) :
    successorCode s (i.val+2) = i.val+2 := by
  obtain ⟨k,h,_,_,_,v⟩ := p.chosen_code a
  have b := (p.frozen y r q e).mp a
  rw [changes_hit] at e
  have u : ¬w.opening (w.parts.ofAxis i) :=
    fun o => e (.inr ((q i).mp (mem_filter.mpr ⟨mem_univ i,o,w.returns.sole o a⟩)))
  have t := h.2.1
  rw [w.former a u] at t
  have g : k = i := by
    by_contra d
    exact e (.inl (.inr ((p.targets_at y r).mpr
      ⟨i,(extra_iff y).mpr ⟨b,k,h.1,d,t⟩,rfl⟩)))
  rwa [g] at v

end

end NR53.Front.Look.ScanEnv
