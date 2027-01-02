import NR53.PloverProgram
import NR53.PloverLedger

/-! Route the old table, old and new labels, scan log and selected entries into a single memory job. -/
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
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {h : Opening c tips roots}
variable {a₀ : TagTable} {g₉ : Log.Book} {ν : Fin n → ℕ}
  {S₀ S₂ labels ps ps' entries : Mem ℕ}
variable {a₁ a₂ : Filing} {f₀ : Reserve.Shelf}
  {d₁ : Drawer F}
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ζ : Pocket F} {raw : Mem (Pile F)} {z₀ : Layers} {bs : Borders.Lines}
  {order₉ : Bins} {r₆ : Filled F} {read : Peek F}
  {D₆ M₉ A₉ B₉ L₉ C₉ K₉ : ℕ} {x₀ : Cabinet F}

abbrev PinnedIn (F : Type) := PreScan F × TagTable × Mem ℕ
abbrev PinnedOut (F : Type) := Filled F × SavedState

def followJob (z : PinnedIn F) (a : Filled F) : MemoryJob F :=
  let r := a.1.1.1.1
  let b := r.1
  let s := b.1.1
  let v := z.1.2.1.1
  let y := a.1.2
  (((v.1.1.1,z.2.1),s,v.2.1.1.2,r.2.1.1),
    (((z.1.1.2.2.1.1,y.1.1.1),y.2.1.1,s.1.1.2.2.2),b.2.1),
    b.2.2,z.1.2.2.1.2,z.2.2)

def selectJob (F : Type) : Code F (PinnedIn F × Filled F) (MemoryJob F) :=
  (.pair (.pair (.pair (.seq .fst (.seq .fst (.seq .snd (.seq .fst (.seq .fst (.seq .fst (.seq .fst .fst)))))))
        (.seq .fst (.seq .snd .fst)))
      (.pair (.seq .snd (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst .fst)))))))
        (.pair (.seq .fst (.seq .fst (.seq .snd (.seq .fst (.seq .fst (.seq .snd (.seq .fst (.seq .fst .snd))))))))
          (.seq .snd (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .fst .fst))))))))))
    (.pair (.pair (.pair (.pair (.seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .snd (.seq .fst .fst))))))
            (.seq .snd (.seq .fst (.seq .snd (.seq .fst (.seq .fst .fst))))))
          (.pair (.seq .snd (.seq .fst (.seq .snd (.seq .snd (.seq .fst .fst)))))
            (.seq .snd (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .snd .snd))))))))))))))
        (.seq .snd (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd .fst))))))))
      (.pair (.seq .snd (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd .snd)))))))
        (.pair (.seq .fst (.seq .fst (.seq .snd (.seq .snd (.seq .fst .snd)))))
          (.seq .fst (.seq .snd .snd))))))

def pinPass (p : Code F (PreScan F) (Filled F)) (v : Code F (MemoryJob F) SavedState) :
    Code F (PinnedIn F) (PinnedOut F) :=
  (.pair .id (.seq .fst p) : Code F (PinnedIn F) _).seq (.pair .snd ((selectJob F).seq v))

theorem pinPass_run (p : Code F (PreScan F) (Filled F)) (v : Code F (MemoryJob F) SavedState)
    (z : PinnedIn F) :
    let a := p.run z.1
    let b := v.run (followJob z a.1)
    (pinPass p v).run z = ((a.1,b.1),a.2+b.2) := by
  simp only [pinPass,selectJob,followJob,Code.run,zero_add]

/-! The ledger combines the two measured executions with one potential at each endpoint. -/
section

def occupied (w : Look R x P) (β h S C M A B D E : ℕ)
    (ρ : Fin n → ℕ) (q : Finset ℕ) :=
  eventRoom w β h S C M A B ρ q + memoryReserve w β S D E ρ

def PinnedFund (c : w.ScanEnv) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (C M K A B D E : ℕ) (g : Log.Book)
    (s : Pause F) (q : ℕ) :=
  ∃ T, Log.Shows c.height T g y.dye y.ranksIn (w.nextOrder y v) ∧
    g.1.2 = (fileOf s).1.2 + #(extrasOf y v) ∧
    q + occupied y c.β c.height c.speed C M A B D E (w.nextOrder y v) T ≤
      occupied w c.β c.height c.speed C M A B D E c.ρ c.allocated + K*c.changes

include y in
theorem EventFund.add_memory (f : EventFund c y d₀ C M₉ K A₉ B₉ g s τ)
    (b : k + memoryReserve y c.β c.speed C₉ K₉ (w.nextOrder y d₀) ≤
      memoryReserve w c.β c.speed C₉ K₉ c.ρ + (C₉+5*K₉)*c.changes) :
    PinnedFund c y d₀ C M₉ (K+(C₉+5*K₉)) A₉ B₉ C₉ K₉ g s (τ+k) := by
  obtain ⟨T,u,v,h⟩ := f
  refine ⟨T,u,v,?_⟩
  unfold occupied
  rw [Nat.add_mul K]
  omega

end

/-! The scan output now includes the next stored parent information, without a full array traversal. -/
def Pinned (h : Opening c tips roots)
    (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (C M K A B D E : ℕ) (o : PinnedOut F × ℕ) :=
  let r := o.1.1
  let a := r.1.1
  let z := a.1.1.1
  let s := z.1.1
  let u := o.1.2
  ∃ v T t e j m l, Scanned h.beginAt s v T t e j m l ∧
    PinnedFund c y v C M K A B D E z.1.2.1 s o.2 ∧ Regime y r.1.2.1 ∧
    Companions n r.1.2.1.1.1 r.2 ∧ ListsAxes r.1.2.2.1 (allEdits w y (c.changesAt s roots)) ∧
    y.HeadsAt (w.nextOrder y v) r.1.2.2.2 ∧
    RoutesFor w y c.chart.2.1 a.2 ∧ ShearsFor y a.1.2 ∧
    a.1.1.2.1 = c.changesAt s roots ∧ Flips w.ranksIn y.ranksIn a.1.1.2.2 ∧
    z.2.1.1.2.1.1.2.1 = c.chart.2.1 ∧
    StoredPeaks y (w.nextOrder y v) c.base u.1 u.2.2 r.1.2.1.1.1 u.2.1

theorem followJob_eq (tips : Mem ℕ) (raw : Mem (Pile F)) (bs : Borders.Lines)
    (order₉ : Bins) (z₀ : Layers) (a : TagTable) (t : Mem ℕ)
    (h₁ : r₆.1.1.1.1.1.2 = (c.drawer s,c.bestList s))
    (h₂ : r₆.1.1.1.1.2.1 = c.changesAt s roots)
    (h₃ : r₆.1.1.1.1.1.1.1 = s) :
    followJob (c.prePages tips roots raw z₀ bs order₉,a,t) r₆ =
      c.memoryJob s roots a t z₀.1 r₆.1.2.1.1 r₆.1.2.2.1 := by
  dsimp only [followJob,prePages]
  rw [c.valid.length,h₁,h₂,h₃]
  rfl

/-! Use the same physical return value for the patch, the postcondition and both cost inequalities. -/
section

set_option maxHeartbeats 1700000 in
include y in
theorem FilledOutput.pin (d : FilledOutput h y read C M₉ K A₉ L₉ B₉ (r₆,τ))
    (b : roots.1 ≤ w.openingRoots.card) (g : Regime w z₀)
    (r : logFactor n ≤ c.β) (hx : c.chart = litData (hopBack x).1.1)
    (v : Denotes x n ζ) (o : Ordered n x) (f : Held.Frame F)
    (a : Tagged w a₀) (u : Aligned w a₀ c.old c.pins entries)
    {prog : Code F (MemoryJob F) SavedState}
    (e : ∀ z, (prog.run z).1 = updateMemory z ∧
      (prog.run z).2 ≤ C₉*tagWork z.1 + K₉*patchWork z.2.1)
    (raw : Mem (Pile F)) (bs : Borders.Lines) (B : Bins) :
    let z := prog.run (followJob (c.prePages tips roots raw z₀ bs B,a₀,entries) r₆)
    Pinned h y C M₉ (K+(C₉+5*K₉)) A₉ B₉ C₉ K₉ ((r₆,z.1),τ+z.2) := by
  obtain ⟨v₀,T,t₀,e₀,j₀,m₀,l₀,p,E,G,U,P₀,Y,H₀,J₀,R₀,D₀,Q₀,_⟩ := d
  have link := followJob_eq tips raw bs B z₀ a₀ entries E D₀ rfl
  obtain ⟨stored,time⟩ := p.memory_step y hx r b g.1.toFiled U.1.toFiled Y v o f a u e
  dsimp only
  rw [link]
  exact ⟨v₀,T,t₀,e₀,j₀,m₀,l₀,p,G.add_memory y time,U,P₀,Y,H₀,J₀,R₀,D₀,Q₀,by rw [E];rfl,stored⟩

end

/-! One uniform code for scanning, updating active indices, group labels, contact lists and saved parent handles. -/
set_option maxHeartbeats 2300000 in
theorem sparse_pinned (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (PinnedIn F) (PinnedOut F)) (C M K A B D₁ E : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} {tips : Mem ℕ} {roots : Ids} {raw : Mem (Pile F)}
      {x₀ : Cabinet F} {D₆ : ℕ} {bs : Borders.Lines} {z : Layers} {ζ : Pocket F} {order₉ : Bins}
      {a : TagTable} {u : Mem ℕ}
      (h : Opening c tips roots) (b : roots.1 ≤ w.openingRoots.card)
      (r : InOrder w x₀ D₆ (c.sourceKit raw z bs)) (g : Regime w z)
      (α : Companions n z.1.1 order₉),
      c.chart = litData (hopBack x).1.1 → logFactor n ≤ c.β →
      n ≤ 2^c.height → c.tree.1.2+4*n ≤ OrderTree.limit c.height →
      Denotes x n ζ → Held.Frame F → Tagged w a → Aligned w a c.old c.pins u →
      ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
      let h' := h.pageStep b r g α
      Pinned (h'.withDir (in_release h' b r.headers g.1 g.2)) y C M K A B D₁ E
        (p.run (c.prePages tips roots raw z bs order₉,a,u)) := by
  obtain ⟨p,read,C,M,K,A,L,B,pos,t⟩ := sparse_filled F
  obtain ⟨q,D₁,E,e⟩ := update_program F
  refine ⟨pinPass p q,C,M,K+(D₁+5*E),A,B,D₁,E,pos,?_⟩
  intro n U H _ D R x P w c tips roots raw x₀ D₆ bs z ζ order₉ a u h b r g α hx l n₀ m₀ v f t₀ a₁ y
  have s := t h b r g α hx l n₀ m₀ v f y
  dsimp only
  rw [pinPass_run]
  exact s.pin y b g l hx v r.now f t₀ a₁ e raw bs order₉

end NR53.Front.Look.ScanEnv
