import NR53.InitLabPeriodInitialSlots
import NR53.TieLabStockWindow
import NR53.InitLabPeriodDualEntry
import NR53.LapwingWatchBegin
import NR53.GrebeFirstBoard

/-! The original room and scale provide all numerical bounds for an initial call. -/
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
open Wedge.Spin Spin.Deferred Spin.Deferred.Ledger
open NR53.Branched.UpperFile
open Recovery.Extract Substitute.Pool
open NR53.Branched.Rescan.Period.Bound Restitch
namespace Projection
variable {K N₀ : ℕ} {slots : Slim.Start F}

theorem small_depth (a : Settings) (h : 0 < a.2.1.1) :
    4*(smallLimit a + 2) + 5 + Period.limit a ≤ 10000*a.2.1.1^4 := by
  have t := Nat.pow_le_pow_right h (by decide : 2 ≤ 4)
  have z : 0 < a.2.1.1 ^ 2 := pow_pos h _
  unfold smallLimit Period.limit
  omega

theorem Starting.bounds (b : Starting a z N A w τ C s) (q : Current a A w L z)
    (y : Room a z N) (h : 0 < a.2.1.1)
    (o : Ledger.Atlas F (Pivots a z) (width z) a.1.1 a.1.2)
    (sp : 200*N ≤ N₀) (fee : 2*Recovery.constantFor δ ≤ K)
    (large : 12*k ≤ K) (kp : 32 ≤ k) (de : 0 < δ) :
    FrameBounds o δ k (smallLimit a) (Period.limit a) N N₀ K (firstCount a z) (params a) := by
  have p := b.pin_limit q h
  have v := Nat.pow_le_pow_right h (by decide : 8 ≤ 12)
  have r := q.rows
  have m := y.main
  refine ⟨h,y.scale,small_depth a h,by omega,by omega,?_,p,sp,by omega,?_,?_,fee,large,kp,de,rfl⟩
  · change firstCount a z ≤ 64*a.2.1.1^12
    unfold firstCount
    omega
  · have t : 0 < a.2.1.1^2 := pow_pos h _
    have u := Nat.mul_le_mul_right (a.2.1.1^2) (by omega : 8 ≤ K)
    unfold Period.limit params
    dsimp
    omega
  have t : 0 < a.2.1.1^8 := pow_pos h _
  have u := Nat.mul_le_mul_right (a.2.1.1^8) (by omega : 6 ≤ K)
  have e := Nat.pow_le_pow_right h (by decide : 4 ≤ 8)
  unfold smallLimit params
  dsimp
  omega

/-! Use the actual visible mask of the saved kit and keep each virtual block within the original ground set. -/
section

theorem first_match (a : Settings) (z : State F) (slots : Slim.Start F) (board : Flip.Board F) :
    Match (width z) (launchTurn a z slots board).1.stock (entryTables a z) :=
  ⟨rfl,(create_match (width z) a.1.2 (Period.limit a) (cabinet z)
    (entryTables a z) z.2.1.2.2 z.2.2).flags⟩

theorem first_screen (q : Current a A w L z) (slots : Slim.Start F) (board : Flip.Board F) :
    Rescan.visible (screened a z) = Rescan.visible a ∩
      Stock.window a.1.2 (launchTurn a z slots board).1.stock z.2.1.2.2 := by
  apply Finset.ext
  intro i
  refine (screened_iff (a:=a) (z:=z) (i:=i)).trans ?_
  refine Iff.trans ?_ Finset.mem_inter.symm
  refine and_congr Iff.rfl (Iff.trans ?_ Stock.in_window.symm)
  have x := (first_match a z slots board).flags ⟨_,leg_bound q i⟩
  change ((launchTurn a z slots board).1.stock.virtual (leg z i.val)) =
    inVirtual (entryTables a z) (leg z i.val) at x
  rw [← x]
  rfl

variable {B₀ : Base (Pivots a z) (width z)}
  {R₀ : Recovery.Region} {ν : Pivots a z → R₀.H}
  {P₀ : Pivots a z → Tagged F (Fin (width z)) (Fin a.1.2)}

theorem anchored_inside (q : Current a A w L z)
    (r : Ledger.Recipe B₀ (cabinet z) C (Recording.label τ) s (height z) a.1.2
      (a.2.1.1^2) (a.2.1.1^4) z.2.2 (savedDepth a z) (Branched.ticket τ) R₀ ν P₀)
    (c : Stock F) (m : Match (width z) c (entryTables a z))
    (used : ∀ i ∉ Restart.realm τ, c.virtual i.val ≠ true) :
    ∀ j, B₀.area j ⊆ Restart.realm τ := by
  intro j i v
  rw [r.anchors.region] at v
  by_contra t
  apply used i t
  rw [m.flags]
  exact (in_virtual r.verified (sizes q)).mpr ⟨_,_,r.anchors.cuts j,v⟩

end

/-! The paid projected board and the exact first lower file initialize one common call state. -/
section
variable {B₀ : Base (Pivots a z) (width z)}
  {R₀ : Recovery.Region} {ν : Pivots a z → R₀.H}
  {P₀ : Pivots a z → Tagged F (Fin (width z)) (Fin a.1.2)}

set_option maxHeartbeats 1400000 in
theorem Starting.operating [NeZero (width z)] [Fintype G]
    (b : Starting a z N A w τ C s) (q : Current a A w L z)
    (y : Room a z N) (h : 0 < a.2.1.1) (hi : (live a z).Nonempty)
    (ink : Restart.Oriented (selected a z) z.2.1.2.2 z.2.1.2.1)
    (ch : Branched.Chart A w (selected a z) (live a z) L z.2.1.1 R P g μ ι)
    (v : Inverse (cabinet z) C (Recording.label τ) (height z) (a.2.1.1^2) (a.2.1.1^4) T)
    (enc : Flip.Encodes board (exposed C (Recording.label τ) (entryTables a z) T)
      (rowBits (width z) (height z)))
    (r : Ledger.Recipe B₀ (cabinet z) C (Recording.label τ) s (height z) a.1.2
      (a.2.1.1^2) (a.2.1.1^4) z.2.2 (savedDepth a z) (Branched.ticket τ) R₀ ν P₀)
    (sh : Renew.Feed.Shelf z.2 a.2.1.1 N slots)
    (sp : 200*N ≤ N₀) (fee : 2*Recovery.constantFor δ ≤ K)
    (large : 12*k ≤ K) (kp : 32 ≤ k) (de : 0 < δ) :
    ∃ o : LowerFiles τ B₀ P₀ (cabinet z) C (savedDepth a z),
      (∀ j, B₀.area j ⊆ Restart.realm τ) ∧
      Kit.Ready (launchTurn a z slots board).kit (a.2.1.1^2) N ∧
      Operating o.atlas A w L (selected a z) (firstCount a z) z.1 (Rescan.marked a)
        (Rescan.visible a) (params a) (launchTurn a z slots board)
        δ k K N₀ N (a.2.1.1^12) (smallLimit a) := by
  let x := launchTurn a z slots board
  have act := first_compact (log₀:=firstBook a z) sh (b.live_input q y h hi ch v enc)
  have ee : Flip.Encodes board (exposed C (Recording.label τ) (entryTables a z) T)
      (Stock.columns (width z) (cabinet z)) := by
    rw [Stock.columns_rows]
    exact enc
  have mx := first_match a z slots board
  obtain ⟨o,mo,info⟩ := begin_watched (l:=z.1) (panel:=x.1.table)
    b.source ch r rfl (pow_pos h _) mx b.sync v b.names ink q.valid ee act
  refine ⟨o,anchored_inside q r x.1.stock mx ?_,?_,?_⟩
  · intro i h₁
    exact act.stage.image.outside i (fun h₂ => h₁
      ((congrArg (fun t : Set (Fin (width z)) => i ∈ t) info.scope).mp h₂))
  · exact act.ready slots
  have lib := (first_primed (a:=a) (z:=z) (board:=board) (log₀:=firstBook a z)
    sh).larger (show N ≤ N₀ by omega)
  have view := first_screen q slots board
  rw [mo.window b.names] at view
  exact Operating.mk_call (a₀:=x.1) (marks:=a.2.2.1) (ids:=(screened a z).2.2.2)
    mo act info ch.aux.gates (b.bounds q y h o.atlas sp fee large kp de)
    (b.first_reserve q h info.gates.light) q.entry lib.library rfl view

end

/-! Join the concrete entry board, the recoverable lower sheets and the first search state. -/
def Opening (a : Settings) (z : State F) (slots : Slim.Start F)
    (A : Mat F a.1.1 a.1.2) (w : Fin a.1.2 → ℤ) (L : Prices a.1.1 d)
    (δ : ℝ) (k K N₀ N : ℕ) : Prop :=
  ∃ (τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z))
    (C : Matrix (Fin (width z)) (Fin (width z)) F) (s : Fin (width z) → ℤ)
    (R₀ : Recovery.Region) (ν : Pivots a z → R₀.H)
    (P₀ : Pivots a z → Tagged F (Fin (width z)) (Fin a.1.2))
    (B₀ : Base (Pivots a z) (width z))
    (o : LowerFiles τ B₀ P₀ (cabinet z) C (savedDepth a z)),
    Starting a z N A w τ C s ∧
    Ledger.Recipe B₀ (cabinet z) C (Recording.label τ) s (height z) a.1.2
      (a.2.1.1^2) (a.2.1.1^4) z.2.2 (savedDepth a z) (Branched.ticket τ) R₀ ν P₀ ∧
    (∀ j, (B₀.axis j).val = (Tables.leaves (entryTables a z)).2 j.val) ∧
    Twin (Branched.layout τ) s ∧
    (∀ j, B₀.area j ⊆ Restart.realm τ) ∧
    (cabinet z).1.1.1.1.1 = (width z,height z) ∧
    Hidden.Matched (cabinet z) (Recording.label τ) s ∧
    Flip.Encodes z.2.1.2.1.1 C (rowBits (width z) (height z)) ∧
    Kit.Ready (launchTurn a z slots (projected a z)).kit (a.2.1.1^2) N ∧
    Operating o.atlas A w L (selected a z) (firstCount a z) z.1 (Rescan.marked a)
      (Rescan.visible a) (params a) (launchTurn a z slots (projected a z))
      δ k K N₀ N (a.2.1.1^12) (smallLimit a)

set_option maxHeartbeats 1200000 in
theorem open_call (q : Current a A w L z) (y : Room a z N) (f : Supports z N)
    (ink : Restart.Oriented (selected a z) z.2.1.2.2 z.2.1.2.1)
    (hi : (live a z).Nonempty) (sh : Renew.Feed.Shelf z.2 a.2.1.1 N slots)
    (sp : 200*N ≤ N₀) (fee : 2*Recovery.constantFor δ ≤ K)
    (large : 12*k ≤ K) (kp : 32 ≤ k) (de : 0 < δ) :
    Opening a z slots A w L δ k K N₀ N := by
  obtain ⟨U,G,t,t₁,D,R,P,g,μ,ι,c⟩ := chart q
  obtain ⟨i,iv⟩ := hi
  have : NeZero (width z) := ⟨ne_of_gt (Nat.zero_lt_of_lt (ι ⟨i,iv⟩).isLt)⟩
  have h : 0 < a.2.1.1 := by
    by_contra! u
    have v := y.row
    rw [show a.2.1.1 = 0 by omega,zero_pow (by decide)] at v
    omega
  obtain ⟨τ,C,s,b⟩ := starting q h f
  have pos : (live a z).Nonempty := ⟨i,iv⟩
  obtain ⟨T,v,enc⟩ := b.project q pos
  obtain ⟨R₀,ν,P₀,B₀,ax,r⟩ := b.archive q
  obtain ⟨o,area,ready,op⟩ := b.operating q y h pos ink c v enc r sh sp fee large kp de
  exact ⟨τ,C,s,R₀,ν,P₀,B₀,o,b,r,ax,b.sync.pair,area,rfl,
    Hidden.matched b.sync.pair (b.source.flat_other c),b.encodes q,ready,op⟩

end Projection

end NR53.Branched.Rescan.Period
