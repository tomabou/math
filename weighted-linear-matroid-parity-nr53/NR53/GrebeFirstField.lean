import NR53.GrebeReportRelate

/-! Index all stored virtual cut records by the exact list of pivots produced by the paid entry program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Matrix Skew Skew.Hubs Wedge Wedge.Recover
open Phys Phys.Reader Phys.Bands.Level Tables Front Ordinary Packing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {a : Settings} {z : State F}
  {d k N : ℕ} {δ : ℝ}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d}
  {τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z)}
  {C : Matrix (Fin (width z)) (Fin (width z)) F} {s : Fin (width z) → ℤ}
  {T : Fin (width z) → Fin (width z) → F} {board : Flip.Board F}
  {U G : Type} [Fintype U] {D : Family F (Fin (width z)) U}
  {R : Hubs D G} {P : G → FamilyOut F (Fin (width z))}
  {g : Fin (width z) → Prop} {μ : Fin (width z) → Fin (width z)}
  {ι : ↥(live a z) → Fin (width z)} {machine : Stock.Engine F k δ}
namespace Projection

abbrev Pivots (a : Settings) (z : State F) := Fin (Tables.leaves (entryTables a z)).1

def savedDepth (a : Settings) (z : State F) (i : Pivots a z) :=
  depths (entryTables a z) ((Tables.leaves (entryTables a z)).2 i.val)

def Register (a : Settings) (z : State F)
    (τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z))
    (C : Matrix (Fin (width z)) (Fin (width z)) F) (s : Fin (width z) → ℤ) : Prop :=
  ∃ (j : Pivots a z → Fin (width z)) (R : Recovery.Region)
    (v : Pivots a z → R.H) (P : Pivots a z → Tagged F (Fin (width z)) (Fin a.1.2)),
    Labels (leavesOf (width z) (height z) (a.2.1.1^2) (a.2.1.1^4) (cabinet z)) j ∧
    (∀ i, (j i).val = (Tables.leaves (entryTables a z)).2 i.val) ∧
    (∀ i, Virtual (height z) (a.2.1.1^4) (cabinet z) (a.2.1.1^2) (savedDepth a z i) (j i)) ∧
    CutRegister (cabinet z) C (Recording.label τ) s (height z) a.1.2
      (a.2.1.1^2) (a.2.1.1^4) z.2.2 j (savedDepth a z) (ticket τ) R v P

structure Starting (a : Settings) (z : State F) (N : ℕ)
    (A : Mat F a.1.1 a.1.2) (w : Fin a.1.2 → ℤ)
    (τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z))
    (C : Matrix (Fin (width z)) (Fin (width z)) F) (s : Fin (width z) → ℤ) : Prop where
  source : Source A w (selected a z) (live a z) τ C s z.2.1.1
  check : Verified (cabinet z) C (Recording.label τ) s
  color : Front.paint (width z) (cabinet z).1.1 = s
  names : Branched.Names (layout τ) z.2.1.2.2
  sync : InSync (layout τ) C s z.2.1.2.1
  cut : Register a z τ C s
  init : Launched a z N τ

theorem starting (q : Current a A w L z) (h : 0 < a.2.1.1) (b : Supports z N) :
    ∃ τ C s, Starting a z N A w τ C s := by
  obtain ⟨_,_,_,_,v,_⟩ := from_current q
  obtain ⟨j,lab,f⟩ := list_virtual v (sizes q) (a.2.1.1^2) (a.2.1.1^4)
  have cuts (i : Pivots a z) :
      Virtual (height z) (a.2.1.1^4) (cabinet z) (a.2.1.1^2) (savedDepth a z i) (j i) := by
    obtain ⟨d,h⟩ := (mem_filter.mp ((lab.range _).mpr ⟨i,rfl⟩)).2
    have y : (j i).val = (Tables.leaves (entryTables a z)).2 i.val := f i
    have p : savedDepth a z i = d := by
      rw [savedDepth,← y]
      exact (v.member_data h.1 h.1.held (height z) (a.2.1.1^4)).1
    rw [p]
    exact h
  obtain ⟨τ,C,s,R,u,P,g,v,o,n,y,l,t⟩ := position_current q h b lab.inj cuts
  exact ⟨τ,C,s,g,v,o,n,y,⟨j,R,u,P,lab,f,cuts,l⟩,t⟩

/-! The board and sides already stored in the current state have the dimension and grading required by the initial inverse transformation. -/
theorem chart (q : Current a A w L z) :
    ∃ (U G : Type) (_ : Fintype U) (_ : Fintype G) (D : Family F (Fin (width z)) U)
      (R : Hubs D G), ∃ P g μ ι,
      Branched.Chart A w (selected a z) (live a z) L z.2.1.1 R P g μ ι := by
  obtain ⟨n,U,G,y,u,D,R,P,g,μ,ι,c⟩ := q.full.ready
  have l : width z = n := c.length
  subst n
  exact ⟨U,G,y,u,D,R,P,g,μ,ι,c⟩

theorem Starting.signs (b : Starting a z N A w τ C s) :
    tones (width z) (height z) = s := by
  have h := Stock.columns_rows (width z) (cabinet z)
  change Stock.columns (width z) (cabinet z) = rowBits (width z) (height z) at h
  rw [tones,← h]
  exact b.color

theorem Starting.encodes (b : Starting a z N A w τ C s) (q : Current a A w L z) :
    Flip.Encodes z.2.1.2.1.1 C (rowBits (width z) (height z)) := by
  obtain ⟨n,τ₀,C₀,s₀,src,held,_⟩ := q.full.shared
  have l : width z = n := src.filed.length
  subst n
  obtain ⟨C₁,t,_,enc,_⟩ := held.form
  have u : C₁ = C := (same_board enc).symm.trans b.sync.fields
  have y : t = (fun i : Fin (width z) => z.2.1.2.1.1.2.1 i.val) :=
    funext fun i => (enc.color i).symm
  have v : Branched.signs t = tones (width z) (height z) := by
    rw [y,b.signs]
    exact b.sync.axes
  have eq : t = rowBits (width z) (height z) := by
    funext i
    have j := congrFun v i
    unfold tones Branched.signs at j
    cases f : t i <;> cases g : rowBits (width z) (height z) i <;> simp [f,g] at j ⊢
  rw [u,eq] at enc
  exact enc

/-! Instantiating the period parameters on the very same table and stock computed at entry. -/
def upper (a : Settings) (z : State F) := start (firstDepot a z) 0

def params (a : Settings) := (a.2.1.1,a.2.1.2,false)

def boardAt (a : Settings) (z : State F) (b : Flip.Board F) :=
  Bottom.refresh ((entryStock a z).strip (upper a z)) (b,z.2.1.2.1.2)

set_option maxHeartbeats 700000 in
theorem Starting.stage (b : Starting a z N A w τ C s) (q : Current a A w L z)
    (y : Room a z N) (h : 0 < a.2.1.1) (hi : (live a z).Nonempty)
    (c : Branched.Chart A w (selected a z) (live a z) L z.2.1.1 R P g μ ι)
    (v : Inverse (cabinet z) C (Recording.label τ) (height z) (a.2.1.1^2) (a.2.1.1^4) T)
    (e : Flip.Encodes board (exposed C (Recording.label τ) (entryTables a z) T)
      (rowBits (width z) (height z))) :
    let x := upper a z
    let t := entryStock a z
    let u := Bottom.shadesAt (layout τ) t x (Wedge.home R)
    let root := Bottom.readPin (width z) x (Wedge.home R)
    Stock.Stage R x t u z.2.1.2.2 (Bottom.names x) root (boardAt a z board)
      g μ a.1.1 z.1 (fun i => μ (ι i)) (params a) (smallLimit a) N (limit a) ∧
    Stock.Background (width z) N (limit a) (a.2.1.1^12) t x ∧
    Stock.Reflects (l:=z.1) R x g (fun i => μ (ι i)) A w L (selected a z) := by
  have f := b.init.stationed b.check (sizes q)
  have main := y.main
  have span := y.span
  have k := (Nat.pow_le_pow_right h (by decide : 2 ≤ 12)).trans y.scale
  have a₀ : limit a ≤ 100*(N+1) := by unfold limit;omega
  have a₁ := q.rows
  have w₁ : height z ≤ a.2.1.1^12 := by omega
  have ready := initial (l:=z.1) (opt:=params a) (y₁:=(board,z.2.1.2.1.2))
    b.source c q.valid q.full.sparse b.check (pow_pos h _)
    (create_match (width z) a.1.2 (limit a) (cabinet z) (entryTables a z) z.2.1.2.2 z.2.2)
    b.sync v b.names (fun i => q.sums _ i.isLt) e f hi q.rows le_rfl
    (by omega) (by omega) a₀ w₁ y.scale
  exact ⟨ready.1,ready.2,Stock.reflects_chart (l:=z.1) c q.valid rfl⟩

end Projection

end NR53.Branched.Rescan.Period
