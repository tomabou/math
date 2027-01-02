import NR53.SwanResult
import NR53.OspreyProgram
import NR53.OspreySame

/-! Update the control panel from the very same scan and expose the already-computed child keys. -/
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
variable {clock₀ : PriceClock} {r₈ : PinnedOut F} {E₉ : ℕ}
variable {s₉ : TimedOut F} {p₉₀ : GroupPanel F}

abbrev ControlIn (F : Type) := TimedIn F × GroupPanel F
abbrev ControlOut (F : Type) := TimedOut F × GroupPanel F

def getPanelJob (z : ControlIn F × TimedOut F) : PanelJob F :=
  (((z.1.1.1.1.1.2.2.1,z.1.1.1.1.2.1.1.2.1.1.2),(z.2.1.1.1.2.1.1,z.2.1.1.1.1.1.1.1.1.2.1)),z.1.2,z.2.1.1.1.2.2.1.1)

def offerPanel (F : Type) : Code F (ControlIn F × TimedOut F) (PanelJob F) :=
  (.pair (.pair (.pair (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .snd .fst)))))))
        (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .fst (.seq .fst (.seq .snd (.seq .fst (.seq .fst .snd)))))))))))
      (.pair (.seq .snd (.seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .fst .fst))))))
        (.seq .snd (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd .fst))))))))))))
    (.pair (.seq .fst .snd)
      (.seq .snd (.seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .snd (.seq .fst .fst)))))))))

def panelPass (p : Code F (TimedIn F) (TimedOut F)) (v : Code F (PanelJob F) (GroupPanel F)) :
    Code F (ControlIn F) (ControlOut F) :=
  (.pair .id (.seq .fst p) : Code F (ControlIn F) _).seq (.pair .snd ((offerPanel F).seq v))

theorem panelPass_run (p : Code F (TimedIn F) (TimedOut F)) (v : Code F (PanelJob F) (GroupPanel F))
    (z : ControlIn F) :
    let a := p.run z.1
    let b := v.run (getPanelJob (z,a.1))
    (panelPass p v).run z = ((a.1,b.1),a.2+b.2) := by
  simp only [panelPass,offerPanel,getPanelJob,Code.run,zero_add]

def nextKeys (r : PinnedOut F) :=
  let a := r.1.1.1
  let z := a.1.1.1
  z.2.1.1.2.1.1.2.1

theorem getPanelJob_eq (c : w.ScanEnv) (p : PriceClock) (u : TimedOut F)
    (a : TagTable) (m : Mem ℕ) (bs : Borders.Lines) (z₀ : Layers) (l : GroupPanel F)
    (raw : Mem (Pile F)) (B : Bins) (tips : Mem ℕ) (roots : Ids) :
    getPanelJob ((((c.prePages tips roots raw z₀ bs B,a,m),p),l),u) =
      (((z₀.1,c.tree),newIndex u.1),l,u.1.1.1.2.2.1.1) := rfl

/-! Reconstruct the control configuration without any matrix, pile, or axis scan. -/
def outConfig (n m β : ℕ) (z : ControlOut F) :=
  panelConfig n m β (nextKeys z.1.1) z.2

def ControlResult (h : Opening c tips roots)
    (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (C M K A B D E : ℕ) (z : ControlOut F × ℕ) :=
  TimedResult h y C M K A B D E (z.1.1,z.2) ∧
    PanelFor y (newIndex z.1.1.1) z.1.2 ∧
    ScanSame (outConfig n x.1.1.1.1.1.2 c.β z.1) (setup (hopBack x) n c.β)

/-! Correctness and amortized bound of the phase, price, and status update. -/
section

set_option maxHeartbeats 2200000 in
include y in
theorem TimedResult.control (d : TimedResult h y C M₉ K A₉ B₉ C₉ K₉ (s₉,τ))
    (b : roots.1 ≤ w.openingRoots.card) (g : Regime w z₀)
    (r : logFactor n ≤ c.β) (hx : c.chart = litData (hopBack x).1.1)
    (v : Denotes x n ζ) (o : Ordered n x) (f : Held.Frame F)
    (t₀ : PanelFor w (z₀.1,c.tree) p₉₀)
    {prog : Code F (PanelJob F) (GroupPanel F)}
    (q : ∀ z, (prog.run z).1 = stepPanel z ∧ (prog.run z).2 ≤ E₉*(z.2.2.1+1))
    (raw : Mem (Pile F)) (bs : Borders.Lines) (B : Bins) (a : TagTable) (m : Mem ℕ) (clock : PriceClock) :
    let z := prog.run (getPanelJob ((((c.prePages tips roots raw z₀ bs B,a,m),clock),p₉₀),s₉))
    ControlResult h y C (M₉+E₉) (K+E₉) (A₉+E₉) B₉ C₉ K₉ ((s₉,z.1),τ+z.2) := by
  obtain ⟨u,a₁⟩ := d
  obtain ⟨v₀,T,t₁,e₀,j₀,m₀,l₀,p,G,U,P₀,Y,H₀,J₀,R₀,D₀,Q₀,O₀,S₀⟩ := u
  dsimp only
  rw [getPanelJob_eq]
  obtain ⟨e,l⟩ := q (((z₀.1,c.tree),newIndex s₉.1),p₉₀,s₉.1.1.1.2.2.1.1)
  rw [e]
  have b₁ := G.edits y b v o f (l.trans (Nat.mul_le_mul_left E₉ (p.edits_price y r h.list b Y)))
  refine ⟨⟨⟨v₀,T,t₁,e₀,j₀,m₀,l₀,p,b₁,U,P₀,Y,H₀,J₀,R₀,D₀,Q₀,O₀,S₀⟩,a₁⟩,?_⟩
  obtain ⟨_,u,_⟩ := G
  have h₁ : CountsFor w (z₀.1,c.tree) := ⟨g.1.toFiled,access_log c.file⟩
  have h₂ : CountsFor y (newIndex s₉.1) := ⟨U.1.toFiled,access_log u⟩
  have z := t₀.next y h₁ h₂ Y (fun _ => edit_pins y) (fun _ => p.edit_active y r h.list)
  refine ⟨z,?_⟩
  have u₉ := congrArg (fun a : Front.Data F => a.2.1) hx
  have e' : nextKeys s₉.1 = (hopBack x).1.1.1.1.2.1 := O₀.trans u₉
  unfold outConfig
  dsimp only
  rw [e']
  exact z.matches h₂ c.β

end

/-! Uniform control update, with access to the next configuration by scalar projections. -/
set_option maxHeartbeats 3000000 in
theorem sparse_panel (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (ControlIn F) (ControlOut F)) (C M K A B D₁ E : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} {tips : Mem ℕ} {roots : Ids} {raw : Mem (Pile F)}
      {x₀ : Cabinet F} {D₆ : ℕ} {bs : Borders.Lines} {z : Layers} {ζ : Pocket F} {order₉ : Bins}
      {a : TagTable} {u : Mem ℕ} {clock : PriceClock} {panel : GroupPanel F}
      (h : Opening c tips roots) (b : roots.1 ≤ w.openingRoots.card)
      (r : InOrder w x₀ D₆ (c.sourceKit raw z bs)) (g : Regime w z)
      (α : Companions n z.1.1 order₉),
      c.chart = litData (hopBack x).1.1 → logFactor n ≤ c.β →
      n ≤ 2^c.height → c.tree.1.2+4*n ≤ OrderTree.limit c.height →
      Denotes x n ζ → Held.Frame F → Tagged w a → Aligned w a c.old c.pins u →
      Quoted x n (z.1,c.tree) clock → PanelFor w (z.1,c.tree) panel →
      ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
      let h' := h.pageStep b r g α
      ControlResult (h'.withDir (in_release h' b r.headers g.1 g.2)) y C M K A B D₁ E
        (p.run (((c.prePages tips roots raw z bs order₉,a,u),clock),panel)) := by
  obtain ⟨p,C,M,K,A,B,D₁,E,pos,t⟩ := sparse_timed F
  obtain ⟨q,L,e⟩ := panel_program F
  refine ⟨panelPass p q,C,M+L,K+L,A+L,B,D₁,E,pos,?_⟩
  intro n U H _ D R x P w c tips roots raw x₀ D₆ bs z ζ order₉ a u clock panel h b r g α hx l n₀ m₀ v f t₀ a₁ a₂ a₃ y
  have d := t h b r g α hx l n₀ m₀ v f t₀ a₁ a₂ y
  dsimp only
  rw [panelPass_run]
  exact d.control y b g l hx v r.now f a₃ e raw bs order₉ a u clock

end NR53.Front.Look.ScanEnv
