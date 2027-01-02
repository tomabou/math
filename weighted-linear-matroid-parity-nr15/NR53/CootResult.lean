import NR53.CootSource
import NR53.CootBind

/-! The two independent debits are paid by the same step. -/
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

section

def PagesOutput (h : Opening c tips roots)
    (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (read : Peek F) (C M K A L B E : ℕ) (o : (Hits F × Rosters) × ℕ) :=
  ∃ t q, o.2 = t + q ∧
    t + B * stock y + E * axisReserve y ≤ B * stock w + E * axisReserve w + B + E ∧
    RosterOutput h y read C M K A L (o.1,q)

include y in
theorem pages_payment (p : Denotes x n ζ) (o : Ordered n x) (g : Held.Frame F)
    (a : t ≤ C*reportTime w + K*(areaCost w+1)) :
    t + C*stock y + K*axisReserve y ≤ C*stock w + K*axisReserve w + C + K := by
  have b := mark_payment y (le_refl (C*reportTime w))
  have d := Nat.mul_le_mul_left K (drop_reserve y p o g)
  simp only [Nat.mul_add] at d
  rw [Nat.mul_add K, Nat.mul_one] at a
  omega

end

/-! Preparing the event from the state before the split. -/
def pageEnv (h : Opening c tips roots) (b : roots.1 ≤ w.openingRoots.card)
    (r : InOrder w x₀ D₆ (c.sourceKit raw z₀ bs)) (g : Regime w z₀)
    (a : Companions n z₀.1.1 order₉) :=
  (c.withSheet r h.list).withDocket (releasedBook (h.withSheet r) b r.headers g.1 a)

theorem Opening.pageStep (h : Opening c tips roots)
    (b : roots.1 ≤ w.openingRoots.card)
    (r : InOrder w x₀ D₆ (c.sourceKit raw z₀ bs)) (g : Regime w z₀)
    (a : Companions n z₀.1.1 order₉) : Opening (pageEnv h b r g a) tips roots :=
  (h.withSheet r).withDocket (releasedBook (h.withSheet r) b r.headers g.1 a)

theorem prelude_eq (h : Opening c tips roots) (b : roots.1 ≤ w.openingRoots.card)
    (r : InOrder w x₀ D₆ (c.sourceKit raw z₀ bs)) (g : Regime w z₀)
    (a : Companions n z₀.1.1 order₉)
    {u : Code F (Kit F × Ids) Borders.Board} {p : Code F (StartParts F) (StartParts F)}
    (v : (u.run (c.sourceKit raw z₀ bs,roots)).1 =
      Borders.sheet (c.sourceKit raw z₀ bs) roots)
    (f : ∀ z, (p.run z).1 = filedStage z ∧ (p.run z).2 ≤ C*beforeFee z)
    (t : (u.run (c.sourceKit raw z₀ bs,roots)).2 ≤ K*reportTime w) :
    let z := (openingPass u p).run (c.prePages tips roots raw z₀ bs order₉)
    z.1 = (pageEnv h b r g a).stageInput tips roots raw z₀.1 z₀.2 ∧
      z.2 ≤ K*reportTime w + 2*C*(areaCost w+1) := by
  dsimp only
  have e : beforeQuery (c.prePages tips roots raw z₀ bs order₉) =
      (c.sourceKit raw z₀ bs,roots) := rfl
  rw [openingPass_run,e,v,passed_pages r h.list b]
  refine ⟨(f _).1.trans (released_eq (h.withSheet r) b r.headers g.1 a _),
    Nat.add_le_add t ((f _).2.trans ?_)⟩
  rw [mul_comm 2 C,mul_assoc]
  exact Nat.mul_le_mul_left _ (before_price (h.withSheet r) b r.headers g.1 z₀.2)

/-! Opening and scanning without the post-opening child lists in the input. -/
set_option maxHeartbeats 1900000 in
theorem sparse_pages (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (PreScan F) (Hits F × Rosters)) (read : Peek F)
      (C M K A L B E : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} {tips : Mem ℕ} {roots : Ids} {raw : Mem (Pile F)}
      {x₀ : Cabinet F} {D₆ : ℕ} {bs : Borders.Lines} {z : Layers} {ζ : Pocket F} {order₉ : Bins}
      (h : Opening c tips roots) (b : roots.1 ≤ w.openingRoots.card)
      (r : InOrder w x₀ D₆ (c.sourceKit raw z bs)) (g : Regime w z)
      (α : Companions n z.1.1 order₉),
      c.chart = litData (hopBack x).1.1 → logFactor n ≤ c.β →
      n ≤ 2^c.height → c.tree.1.2+4*n ≤ OrderTree.limit c.height →
      Denotes x n ζ → Held.Frame F →
      ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
      let h' := h.pageStep b r g α
      PagesOutput (h'.withDir (in_release h' b r.headers g.1 g.2)) y read C M K A L B E
        (p.run (c.prePages tips roots raw z bs order₉)) := by
  obtain ⟨p,f,C,M,K,A,L,pos,t⟩ := sparse_first F
  obtain ⟨q,B,u⟩ := sheet_program F
  obtain ⟨E,c₀,v⟩ := filed_program F
  refine ⟨(openingPass q c₀).seq p,f,C,M,K,A,L,B,2*E,pos,?_⟩
  intro n U H _ D R x P w c tips roots raw x₀ D₆ bs z ζ order₉ h b r g α k o n₀ m₀ l a y
  obtain ⟨e,d⟩ := r.run h.list b u
  obtain ⟨e₁,d₁⟩ := prelude_eq h b r g α e v d
  dsimp only
  rw [Code.run,e₁]
  exact ⟨_,_,rfl,pages_payment y l r.now a d₁,
    t (h.pageStep b r g α) b r.headers g k o n₀ m₀ l r.now a y⟩

end NR53.Front.Look.ScanEnv
