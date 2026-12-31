import NR53.CootSource
import NR53.CootBind
import NR53.CootResult

/-! Edits after the merge have size controlled by splits, label changes, and the front of the scan. -/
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
variable {C₅ K₉ M₉ A₉ L₉ B₉ E₉ t₉ q₉ : ℕ} {read : Peek F}
  {r₅ : Hits F × Rosters}

section

include y in
theorem Scanned.edits_price (p : Scanned u s d₀ T t e j m l)
    (r : logFactor n ≤ c.β) (a : Log.Listed roots w.openingRoots)
    (b : roots.1 ≤ w.openingRoots.card)
    (z : ListsAxes d (allEdits w y (c.changesAt s roots))) :
    d.1.1+1 ≤ areaCost w+y.relabeled.card+c.surcharge roots := by
  rw [z.length,allEdits]
  have f := front_axes (n:=n) (simple_changes c s roots) (fun _ e => p.front_bound y r a b e)
  have v := (Nat.le_mul_of_pos_right _ c.speed_pos).trans (p.front_charge y r roots)
  rw [f.length] at v
  have u := card_union_le (splitting w) y.relabeled
  have h := card_union_le (splitting w ∪ y.relabeled) (frontAxes n (c.changesAt s roots))
  unfold areaCost
  omega

end

/-! Amortize both the prelude and the final refresh together with the execution. -/
section

def eventRoom (w : Look R x P) (β h S C M A B : ℕ) (ρ : Fin n → ℕ) (q : Finset ℕ) :=
  groupRoom w β h S C M A ρ q + B*stock w

def EventFund (c : w.ScanEnv) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (C M K A B : ℕ) (g : Log.Book)
    (s : Pause F) (q : ℕ) :=
  ∃ T, Log.Shows c.height T g y.dye y.ranksIn (w.nextOrder y v) ∧
    g.1.2 = (fileOf s).1.2 + #(extrasOf y v) ∧
    q + eventRoom y c.β c.height c.speed C M A B (w.nextOrder y v) T ≤
      eventRoom w c.β c.height c.speed C M A B c.ρ c.allocated + K*c.changes

include y in
theorem GroupFund.settle (f : GroupFund c y d₀ C M₉ K A₉ g s t)
    (b : roots.1 ≤ w.openingRoots.card) (p : Denotes x n ζ) (o : Ordered n x) (g₀ : Held.Frame F)
    (r : j + B₉ * stock y + E₉ * axisReserve y ≤ B₉ * stock w + E₉ * axisReserve w + B₉ + E₉)
    (l : k ≤ D₉*(areaCost w+y.relabeled.card+c.surcharge roots)) :
    EventFund c y d₀ C (M₉+D₉) (K+D₉+B₉+E₉) (A₉+E₉+D₉) B₉ g s (j+t+k) := by
  obtain ⟨T,u,v,a⟩ := f
  refine ⟨T,u,v,?_⟩
  have h := Nat.le_mul_of_pos_right (B₉+E₉) (c.speed_pos.trans_le c.physical_floor)
  have y₁ := Nat.mul_le_mul_left D₉ (drop_reserve y p o g₀)
  have y₂ := Nat.mul_le_mul_left D₉ (surcharge_plus (c:=c) y b)
  unfold eventRoom groupRoom RoomFor
  unfold groupRoom RoomFor at a
  linarith only [a,r,l,y₁,y₂,h]

end

/-! Refresh the persisted directory by applying the edit list returned by the same scan. -/
abbrev Filled (F : Type) := (Hits F × Rosters) × Bins

def finalPages (z : PreScan F) (r : Hits F × Rosters) : PageIn :=
  (z.2.1.1.2.2.1,z.1.2.2.1,r.2.1.1,r.2.2.1.1)

def pagesInput (F : Type) : Code F (PreScan F × (Hits F × Rosters)) PageIn :=
  let s : Code F (PreScan F × (Hits F × Rosters)) _ := .seq .snd .snd
  .pair (.seq .fst (.seq .snd (.seq .fst (.seq .fst (.seq .snd (.seq .snd .fst))))))
    (.pair (.seq .fst (.seq .fst (.seq .snd (.seq .snd .fst))))
      (.pair (s.seq (.seq .fst .fst)) (s.seq (.seq .snd (.seq .fst .fst)))))

def fillPass (p : Code F (PreScan F) (Hits F × Rosters)) (u : Code F PageIn Bins) :
    Code F (PreScan F) (Filled F) :=
  (.pair .id p : Code F (PreScan F) _).seq (.pair .snd ((pagesInput F).seq u))

theorem fillPass_run (p : Code F (PreScan F) (Hits F × Rosters)) (u : Code F PageIn Bins)
    (z : PreScan F) :
    let a := p.run z
    let b := u.run (finalPages z a.1)
    (fillPass p u).run z = ((a.1,b.1),a.2+b.2) := by
  simp only [fillPass,Code.run,pagesInput,finalPages,zero_add]

/-! The same result now includes the retained lists and their consistency. -/
def FilledOutput (h : Opening c tips roots)
    (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (read : Peek F) (C M K A L B : ℕ) (o : Filled F × ℕ) :=
  let a := o.1.1.1
  let z := a.1.1.1
  let s := z.1.1
  ∃ v T t e j m l, Scanned h.beginAt s v T t e j m l ∧
    z.2 = (c.drawer s,c.bestList s) ∧
    EventFund c y v C M K A B z.1.2.1 s o.2 ∧ Regime y o.1.1.2.1 ∧
    Companions n o.1.1.2.1.1.1 o.1.2 ∧
    ListsAxes o.1.1.2.2.1 (allEdits w y (c.changesAt s roots)) ∧
    y.HeadsAt (w.nextOrder y v) o.1.1.2.2.2 ∧
    RoutesFor w y c.chart.2.1 a.2 ∧ ShearsFor y a.1.2 ∧
    a.1.1.2.1 = c.changesAt s roots ∧ Flips w.ranksIn y.ranksIn a.1.1.2.2 ∧
    y.Memorized (w.nextOrder y v) c.award (c.slim s) ∧
    y.PeakPins c.award (c.slim s) (c.selectedPins s) ∧
    ∀ i : Fin n, let a := read.run (z.2,i.val)
      a.1 = (c.slim s i.val,c.selectedPins s i.val) ∧ a.2 ≤ L*c.speed

/-! Reading the returned edits suffices even when the same axis changes in both stages. -/
section

include y in
theorem PagesOutput.finish (p : PagesOutput h y read C M₉ K A₉ L₉ B₉ E₉ (r₅,τ))
    (a : LiveGroups w.guide.stage.pin a₃) (l : Companions n a₃.1 order₉)
    (b : roots.1 ≤ w.openingRoots.card) (v : Denotes x n ζ) (o : Ordered n x)
    (g₀ : Held.Frame F) (r : logFactor n ≤ c.β)
    (k : q₉ ≤ D₉*(r₅.2.2.1.1.1+1)) :
    FilledOutput h y read C (M₉+D₉) (K+D₉+B₉+E₉) (A₉+E₉+D₉) L₉ B₉
      ((r₅,revised order₉ a₃ r₅.2.1.1 r₅.2.2.1.1),τ+q₉) := by
  obtain ⟨j₅,t₅,e₅,L,v₅,T,t,e,j,m,l₅,s,e₁,B,V,Z,P₅,H₀,E,H₁,H₂,H₃,r₀⟩ := p
  have b₀ := s.edits_price y r h.list b Z
  refine ⟨v₅,T,t,e,j,m,l₅,s,e₁,?_,V,?_,Z,P₅,H₀,E,H₁,H₂,H₃,r₀⟩
  · change τ = j₅+t₅ at e₅
    subst τ
    exact B.settle y b v o g₀ L (k.trans (Nat.mul_le_mul_left D₉ b₀))
  exact companion_move a.toFiled V.1.toFiled Z l (fun _ e => edit_pins y e)

end

/-! A post-event roster ready for the next child-list update. -/
set_option maxHeartbeats 1900000 in
theorem sparse_filled (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (PreScan F) (Filled F)) (read : Peek F)
      (C M K A L B : ℕ), 0 < C ∧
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
      FilledOutput (h'.withDir (in_release h' b r.headers g.1 g.2)) y read C M K A L B
        (p.run (c.prePages tips roots raw z bs order₉)) := by
  obtain ⟨p,f,C,M,K,A,L,B,E,pos,t⟩ := sparse_pages F
  obtain ⟨q,D₉,u⟩ := page_update_program F
  refine ⟨fillPass p q,f,C,M+D₉,K+D₉+B+E,A+E+D₉,L,B,pos,?_⟩
  intro n U H _ D R x P w c tips roots raw x₀ D₆ bs z ζ order₉ h b r g α k o n₀ m₀ l a y
  have v := t h b r g α k o n₀ m₀ l a y
  let z₅ := c.prePages tips roots raw z bs order₉
  obtain ⟨e,d⟩ := u (finalPages z₅ (p.run z₅).1)
  dsimp only
  rw [fillPass_run,e]
  exact v.finish y g.1 α b l r.now a o d

end NR53.Front.Look.ScanEnv
