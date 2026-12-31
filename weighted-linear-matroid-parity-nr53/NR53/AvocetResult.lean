import NR53.MurreRead
import NR53.PetrelResult
import NR53.AvocetData

/-! Validity of the scan source assembled from current labels, the price clock, and the list of openings. -/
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
variable {r₉ : ControlOut F} {u₉ : Mem ℕ} {p₈ : ScanSupply F}
  {stamp₀ : FitsSupply p₈ x n c.β}

def liveSupply (x : Cabinet F) (n : ℕ) (clock : PriceClock) (v : GroupPanel F)
    (roots : Ids) (raw : Mem (Pile F)) : ScanSupply F :=
  ((panels n 0 x v).1,(true,tickClock clock (elapsed x),rootMask roots),raw)

theorem Opening.live (h : Opening c tips roots) (g : Regime w z₀)
    (p : Quoted x n (z₀.1,c.tree) clock₀) (t : PanelFor w (z₀.1,c.tree) p₉₀)
    (a : ReadsCoeff w raw) : FitsSupply (liveSupply x n clock₀ p₉₀ roots raw) x n c.β := by
  have u : CountsFor w (z₀.1,c.tree) := ⟨g.1.toFiled,access_log c.file⟩
  have e := t.matches u c.β
  exact ⟨e,local_read p u e (header_read h.list) a⟩

def withSupply (c : w.ScanEnv) (d : FitsSupply p₈ x n c.β) : w.ScanEnv :=
  { c with supply := p₈, supply_ok := d }

theorem Opening.withSupply (h : Opening c tips roots) (d : FitsSupply p₈ x n c.β) :
    Opening (c.withSupply d) tips roots :=
  ⟨h.heads,h.list,h.shape,h.room,h.links⟩

/-! The numerical card and plate are the outstanding numerical inputs. The old price vector and scan configuration are absent. -/
def gather (s : LeafIn F) (mask : Mem Bool) : ControlIn F :=
  let y := s.1.1
  let b := y.2.1.1
  let v := s.2.1
  let t := v.2.2.1
  let cfg := panelConfig b.1.1.1 y.1.1.1 v.2.1 v.2.2.2 s.2.2.2
  let u := (true,tickClock s.2.2.1 t,mask)
  let man := ((v.1,cfg,u,y.1.2.1,t),b.2)
  let plan := (y.1,((b.1,man),y.2.1.2),y.2.2)
  (((plan,s.1.2),s.2.2.1),s.2.2.2)

theorem gather_eq (c : w.ScanEnv) (tips : Mem ℕ) (roots : Ids)
    (raw : Mem (Pile F)) (z : Layers) (bs : Borders.Lines) (B : Bins)
    (a : TagTable) (u : Mem ℕ) (clock : PriceClock) (v : GroupPanel F)
    (d : FitsSupply (liveSupply x n clock v roots raw) x n c.β) :
    gather (c.leafIn tips roots raw z bs B a u clock v) (rootMask roots) =
      ((((c.withSupply d).prePages tips roots raw z bs B,a,u),clock),v) := by
  dsimp only [gather,leafIn]
  rw [c.valid.length]
  rfl

/-! The controller uses only fixed-size wiring and the clock increment after the mask has been computed. -/
theorem fixed_gather :
    Fixed F (fun s : LeafIn F × Mem Bool => gather s.1 s.2) := by
  have z := Fixed.var (F:=F) (X:=LeafIn F × Mem Bool)
  have a := z.fst
  have y := a.fst.fst
  have b := y.snd.fst.fst
  have v := a.snd.fst
  have t := v.snd.snd.fst
  have n₀ := b.fst.fst.fst
  have m₀ := y.fst.fst.fst
  have j := Fixed.lit (X:=LeafIn F × Mem Bool) (0:F)
  have w := ((Fixed.bit false).pair ((Fixed.num 0).pair j)).empty
  have cfg := (((n₀.pair m₀).pair (v.snd.snd.snd.pair (j.empty.empty.pair j.empty))).pair
    (w.pair a.snd.snd.snd)).pair (m₀.pair (n₀.pair v.snd.fst))
  have u := (Fixed.bit true).pair ((fixed_tickClock a.snd.snd.fst t).pair z.snd)
  have man := (v.fst.pair (cfg.pair (u.pair (y.fst.snd.fst.pair t)))).pair b.snd
  have plan := y.fst.pair (((b.fst.pair man).pair y.snd.fst.snd).pair y.snd.snd)
  exact ((plan.pair a.fst.snd).pair a.snd.snd.fst).pair a.snd.snd.snd

/-! Constructing the mask costs one charged visit per entry of the opening list even when names repeat. -/
set_option maxHeartbeats 850000 in
theorem gather_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (LeafIn F) (ControlIn F)) (C : ℕ), ∀ v,
      (p.run v).1 = gather v (rootMask (leafRoots v)) ∧
        (p.run v).2 ≤ C*((leafRoots v).1+1) := by
  let T := fun v : LeafIn F => (((leafRoots v).1+1:ℕ):ℝ)
  have h : Budget T := fun v => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have s := Paid.input (F:=F) (a:=@id (LeafIn F)) (T:=T)
  have a := ((Fixed.bit (F:=F) (X:=LeafIn F) false).empty).paid id h
  have y := (Fixed.bit (F:=F) (X:=LeafIn F × ℕ) true).paid id
    (T:=fun _ => 1) (fun _ => le_rfl)
  have b := paid_overWrite (u:=fun _ : LeafIn F => fun _ => true)
    a s.fst.fst.snd.snd.snd.snd h (U:=fun _ => 1) (fun _ => le_rfl)
    (fun v => by rw [mul_one]; exact Nat.cast_le.mpr (Nat.le_succ _)) y
  obtain ⟨p,C,q⟩ := (s.pair b).thenFixed fixed_gather h
  refine ⟨p,C,fun v => ⟨(q v).1,?_⟩⟩
  exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*(((leafRoots v).1+1:ℕ):ℝ) from (q v).2)

/-! The cost of preparing the mask and handles fits in the charge for this event plus the decrease in unopened groups. -/
section

theorem mask_allowance (c : w.ScanEnv) (roots : Ids) :
    roots.1+1 ≤ c.surcharge roots := by
  rw [surcharge,Nat.add_comm c.changes]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ c.speed_pos)
    (c.speed_pos.trans_le c.physical_floor)

set_option maxHeartbeats 2200000 in
include y in
theorem ControlResult.prepend (d : ControlResult h y C M₉ K A₉ B₉ C₉ K₉ (r₉,τ))
    (b : roots.1 ≤ w.openingRoots.card) (p : Denotes x n ζ) (o : Ordered n x)
    (f : Held.Frame F) (r : k ≤ E₉*(roots.1+1)) :
    ControlResult h y C (M₉+E₉) (K+E₉) (A₉+E₉) B₉ C₉ K₉ (r₉,k+τ) := by
  obtain ⟨⟨⟨v₀,T,t₁,e₀,j₀,m₀,l₀,p₀,G,U,P₀,Y,H₀,J₀,R₀,D₀,Q₀,O₀,S₀⟩,a₁⟩,h₀⟩ := d
  have b₁ := G.edits y b p o f
    (r.trans (Nat.mul_le_mul_left E₉ ((mask_allowance c roots).trans (Nat.le_add_left ..))))
  rw [Nat.add_comm k]
  exact ⟨⟨⟨v₀,T,t₁,e₀,j₀,m₀,l₀,p₀,b₁,U,P₀,Y,H₀,J₀,R₀,D₀,Q₀,O₀,S₀⟩,a₁⟩,h₀⟩

end

/-! One deterministic sparse event, including the cost of constructing the shift source on demand. -/
set_option maxHeartbeats 4400000 in
theorem sparse_leaf (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (LeafIn F) (ControlOut F)) (C M K A B D₁ E : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} {tips : Mem ℕ} {roots : Ids} {raw : Mem (Pile F)}
      {x₀ : Cabinet F} {D₆ : ℕ} {bs : Borders.Lines} {z : Layers} {ζ : Pocket F} {order₉ : Bins}
      {a : TagTable} {u : Mem ℕ} {clock : PriceClock} {panel : GroupPanel F}
      (h : Opening c tips roots) (b : roots.1 ≤ w.openingRoots.card)
      (r : InOrder w x₀ D₆ (c.sourceKit raw z bs)) (g : Regime w z)
      (α : Companions n z.1.1 order₉) (coef : ReadsCoeff w raw)
      (pr : Quoted x n (z.1,c.tree) clock) (pa : PanelFor w (z.1,c.tree) panel),
      c.chart = litData (hopBack x).1.1 → logFactor n ≤ c.β →
      n ≤ 2^c.height → c.tree.1.2+4*n ≤ OrderTree.limit c.height →
      Denotes x n ζ → Held.Frame F → Tagged w a → Aligned w a c.old c.pins u →
      ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
      let h₁ := h.withSupply (h.live g pr pa coef)
      let h' := h₁.pageStep b r g α
      ControlResult (h'.withDir (in_release h' b r.headers g.1 g.2)) y C M K A B D₁ E
        (p.run (c.leafIn tips roots raw z bs order₉ a u clock panel)) := by
  obtain ⟨p,C,M,K,A,B,D₁,E,pos,t⟩ := sparse_panel F
  obtain ⟨q,L,e⟩ := gather_program F
  refine ⟨q.seq p,C,M+L,K+L,A+L,B,D₁,E,pos,?_⟩
  intro n U H _ D R x P w c tips roots raw x₀ D₆ bs z ζ order₉ a u clock panel h b r g α coef pr pa
    hx l n₀ m₀ v f t₀ a₁ y
  have d := h.live g pr pa coef
  have h₁ := h.withSupply d
  have h₂ := t h₁ b r g α hx l n₀ m₀ v f t₀ a₁ pr pa y
  let src := c.leafIn tips roots raw z bs order₉ a u clock panel
  have b₀ : (q.run src).2 ≤ L*(roots.1+1) := (e src).2
  have a₂ := (e src).1.trans (gather_eq c tips roots raw z bs order₉ a u clock panel d)
  dsimp only [Code.run]
  rw [a₂]
  exact h₂.prepend y b v r.now f b₀

end NR53.Front.Look.ScanEnv
