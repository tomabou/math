import NR53.InitLabPeriodAfterCross
import NR53.InitLabPeriodRedo
import NR53.InitLabPeriodRange
import NR53.InitLabPeriodCodeReal
import NR53.WideLabUpperLocalPair
import NR53.InitLabPeriodAnchorTier
import NR53.InitLabPeriodFence
import NR53.InitLabPeriodCertified
import NR53.InitLabPeriodCreateSlot
import NR53.InitLabPeriodSaves

/-! Measure the renewed boundary by the full path of a hidden leaf or the first strict crossing on an ordinary path. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix
variable {mask : Mem Bool} {ρ len : Mem ℕ}
open scoped Classical
namespace Bound

def stopDepth (D t : ℕ) (mask : Mem Bool) (i : ℕ) (h : Pile F) :=
  if mask i then 1 else h.2.1 - crossing (4*D+t) h

def rawMark (mask : Mem Bool) (M : Mem ℕ) (i : ℕ) :=
  if mask i then 0 else M i

structure Window (d u : ℕ) (h : Pile F) : Prop where
  held : u ≤ h.2.1
  remaining : above h u ≤ d
  crossed : u ≠ 0 → d < through h u

theorem first_window (v : TrueDepth h) (D : ℕ) :
    Window D (h.2.1 - crossing D h) h := by
  obtain ⟨l,p,q⟩ := reached v D
  have e := Nat.sub_sub_self l
  exact ⟨Nat.sub_le _ _,by rw [above,e];exact p,fun w => by
    rw [through,e];apply q;omega⟩

theorem window_when (v : TrueDepth h) (y : mask i.val = true → pathLength h h.2.1 ≤ 4*D+t) :
    Window (4*D+t) (rawMark mask (fun i => stopDepth D t mask i h) i.val) h := by
  dsimp only [rawMark,stopDepth]
  split
  next b =>
    exact ⟨Nat.zero_le _,by rw [above,Nat.sub_zero];exact y b,fun u => (u rfl).elim⟩
  exact first_window v _

theorem Window.seal (v : Window d u h) (y : d < h.1) : u = h.2.1 := by
  apply v.held.eq_or_lt.resolve_right
  intro e
  have a := path_mono h (show 1 ≤ h.2.1-u by omega)
  rw [path_pop,path_zero,add_zero] at a
  exact y.not_ge (a.trans v.remaining)

theorem Window.above_level (v : Window d u h) (m : 0 < h.2.1) (a : h.1 ≤ d) :
    u < h.2.1 := by
  refine v.held.eq_or_lt.resolve_left ?_
  rintro rfl
  have b := v.crossed m.ne'
  rw [through,Nat.sub_self,zero_add,path_pop,path_zero,add_zero] at b
  exact b.not_ge a

theorem Window.down (v : Window d u h) (m : 0 < h.2.1) (a : h.1 ≤ d) :
    Window (d-h.1) u (Pile.pop h) := by
  have q := v.above_level m a
  have e : h.2.1-u = (Pile.pop h).2.1-u+1 := by simp only [Pile.pop];omega
  refine ⟨show u ≤ h.2.1-1 by omega,?_,?_⟩
  · have y := v.remaining
    rw [above,e,path_pop] at y
    unfold above
    omega
  intro g
  have y := v.crossed g
  rw [through,e,path_pop] at y
  unfold through
  omega

theorem clock_at (v : TrueDepth h) (i : ℕ)
    (g : mask i = true → pathLength h h.2.1 ≤ 4*D+t)
    (u : mask i = true → 4*D < pathLength h h.2.1 + len i + t) :
    WithinTime D t (stopDepth D t mask i h) (anchor mask ρ len i h) := by
  unfold stopDepth anchor
  split
  next w =>
    refine ⟨by rw [seedPath_height];omega,?_,?_⟩
    · rw [above,seedPath_height,Nat.add_sub_cancel,seedPath_path _ _ _ _ le_rfl]
      exact g w
    intro _
    rw [through,seedPath_height,Nat.add_sub_cancel,full_path]
    exact u w
  have z := first_window v (4*D+t)
  exact ⟨z.held,z.remaining,fun h => by have := z.crossed h;omega⟩

end Bound
end

/-! The postorder view distinguishes true virtual leaves and exposed pairs even after disjoint merges. -/
section
open Matrix Finset Skew Wedge Front Phys Refill Restitch
variable {F : Type} [Field F] [DecidableEq F] {n d o m a b : ℕ}
variable {x : File F} {r : Bool} {i j k : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root f g : Fin n → Fin n} {r₀ : Mem ℕ} {h h' : Fin n → Pile F}
  {C : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ Q₀ Q₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {G T R : Fin n → FamilyOut F (Fin n)}
open Reader
open Spin
open NR53.Wedge.Spin.Deferred
variable {ρ : Fin n → Fin n} {c c₁ c₂ : Upper (Fin n)}
variable {ν : Fin n → Fin n}
variable {mask : Mem Bool}
namespace Bound

theorem coded_upper
    (q : Upper.Routed (tag x n) (StoredAt n x.rows x.blocks) r o c ρ π p s P₀ A₀)
    (label : ∀ k, x.root k.val = (root k).val)
    (a : Refill.Labels root ρ c)
    (even : c.FitsLeaves π s) (base : ∀ i ∈ c.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ c.zone, s i = tones n x.rows i)
    (clean : (tag x n).Fresh o c.zone) (fits : FitsInside c.full A₀ C)
    (inside : ∀ i ∈ c.zone, mask i.val = true ↔ i ∈ c.hidden)
    (large : ∀ i ∈ c.hidden, ¬TwoAxes {k | root k = root i}) :
    Coded x mask (o+c.nodes) c.full := by
  induction q with
  | real h =>
    exact coded_real h label a even base paint clean fits (fun i v z => (inside i v).mp z)
  | @cut o α ρ π p s l j _ pin names _ _ =>
    intro i m
    change Codes x mask (x.pile n o) (x.pin n o i)
      {k | (Spin.Structure.stretchBy l α).together k i}
    have f (k) (w : k ∈ α.zone) : x.root k.val = j.val := by
      rw [label,(a _ w).1,names _ w]
    have b : (x.cell i.val o).1 = j.val := by rw [before clean m,File.seed,f i m]

    have j₀ : x.pin n o i = j := by
      rw [File.pin,dite_eq_left (b.trans_lt j.isLt)]
      exact Fin.ext b
    rw [show {k | (Spin.Structure.stretchBy l α).together k i} = α.zone from
      Set.ext fun _ => and_iff_left m,j₀]
    refine .virtual ?_ (fun _ v => (inside _ v).mpr v) ?_ f
    · intro k v
      rw [File.pile,before clean v]
      rfl
    have eq : α.zone = {k | root k = root j} := Set.ext (a j pin).2
    rw [eq]
    exact large j pin
  | @merge o c d ρ π p s P₁ P₂ B₁ B₂ left right sep h k =>
    have g := left.kept.taped.built
    have u := right.kept.taped.built
    obtain ⟨l,t⟩ := fits.join g.confined u.confined sep
    have p₁ := h a.1 even.1 (fun _ y => base _ (.inl y)) (fun _ y => paint _ (.inl y))
      (clean.sub Set.subset_union_left) l
      (fun _ y => (inside _ (.inl y)).trans
        (or_iff_left (fun g => Set.disjoint_left.mp sep y (d.hidden_subset g))))
      (fun _ y => large _ (.inl y))
    have p₂ := k a.2 even.2 (fun _ y => base _ (.inr y)) (fun _ y => paint _ (.inr y))
      (clean.next sep left.kept.taped.span) t
      (fun _ y => (inside _ (.inr y)).trans
        (or_iff_right (fun g => Set.disjoint_left.mp sep.symm y (c.hidden_subset g))))
      (fun _ y => large _ (.inr y))
    rw [Upper.nodes,← Nat.add_assoc]
    exact p₁.merge p₂ sep right.kept.taped.span (Nat.le_add_right _ _)

  | raise c pos held allow legal off cross sm range all entry data ih =>
    have child := c.kept.taped.built.down fits cross
    obtain ⟨_,_,t⟩ := upper_placed c label a even base paint clean child
    have z := ih a even base paint clean child inside large
    rw [Upper.nodes,← Nat.add_assoc]
    exact z.push t held entry
  | adjust _ _ y v =>
    exact v (a.congr (fun _ q => (y _ q).2.2.2.symm))
      (even.congr (fun _ q => ⟨(y _ q).1.symm,(y _ q).2.2.1.symm⟩))
      (fun _ q => (y _ q).1.trans (base _ q)) (fun _ q => (y _ q).2.2.1.trans (paint _ q))
      clean fits inside large

end Bound
end

/-! The threshold is synchronous on each whole group. At a crossing all current axes are real and point to the same postorder record. -/
section
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}

section
variable {mask : Mem Bool} {c : Fin n} {u u' : Fin n → Pile F} {w : ℕ}
variable {M len : Mem ℕ} {σ : Fin n → Set (Fin n) → Prop} {D t H : ℕ} {K : Set (Fin n)}
namespace Bound

def Matching (x : Refill.File F) (mask : Mem Bool) (M : Mem ℕ)
    (L : Set (Fin n)) (σ : Fin n → Set (Fin n) → Prop) :=
  (∀ j K, K ⊆ L → TwoAxes K → (∀ i ∈ K, mask i.val ≠ true) → σ j K) ∧
  (∀ j K, K ⊆ L → ¬TwoAxes K → (∀ i ∈ K, mask i.val = true) →
    (∀ i ∈ K, x.root i.val = j.val) → σ j K) ∧
  (∀ k < x.count, ∀ j K, K ⊆ L → j ∈ K → x.pin n (k+1) j = j →
    (∀ i, Selected x n k i ↔ i ∈ K) → (∀ i ∈ K, mask i.val ≠ true) →
    (∀ i ∈ K, M i.val = (x.pile n (k+1) i).2.1) →
    (∀ i ∈ K, 0 < M i.val) → σ j K)

theorem Matching.sub (q : Matching x mask M L σ) (e : K ⊆ L) :
    Matching x mask M K σ :=
  ⟨fun j A t => q.1 j A (t.trans e),fun j A t => q.2.1 j A (t.trans e),
    fun i y j A t => q.2.2 i y j A (t.trans e)⟩

theorem Codes.fenced (v : Codes x mask u j L)
    (clock : ∀ i ∈ L, Window D (rawMark mask M i.val) (u i))
    (marker : ∀ i ∈ L, mask i.val = true → M i.val = 1)
    (accept : Matching x mask M L σ) (len : Mem ℕ) :
    Fenced (fun i : Fin n => M i.val) σ (adjusted n mask x.root len u) L j := by
  induction v generalizing D with
  | pair flat real two =>
    refine .stop ?_ (accept.1 _ _ (Set.Subset.refl _) two real)
    intro i h
    have y := (clock i h).held
    rw [rawMark,ite_eq_right (real _ h),flat _ h] at y
    rw [adjusted,anchor,ite_eq_right (real _ h),flat _ h]
    exact Nat.eq_zero_of_le_zero y
  | virtual flat hidden wide key =>
    refine .stop ?_ (accept.2.1 _ _ (Set.Subset.refl _) wide hidden key)
    intro i h
    rw [marker i h (hidden _ h),adjusted,anchor_size,ite_eq_left (hidden _ h),flat _ h]
  | @post u j L k t time head pin area active level amount _ ih =>
    rcases lt_or_ge D t with b|b
    · have sealed (i) (m : i ∈ L) : rawMark mask M i.val = (u i).2.1 :=
        (clock i m).seal (b.trans_eq (amount _ m).symm)
      have real (i) (m : i ∈ L) : mask i.val ≠ true := by
        intro g
        have z := sealed i m
        rw [rawMark,ite_eq_left g] at z
        exact (active _ m).ne z

      have done (i) (m : i ∈ L) : M i.val = (u i).2.1 := by
        simpa only [rawMark,ite_eq_right (real _ m)] using sealed i m
      refine .stop ?_ (accept.2.2 _ time _ _ (Set.Subset.refl _) head pin area real
        (fun i m => (done i m).trans (level _ m))
        (fun i m => (active _ m).trans_eq (done i m).symm))
      intro i m
      rw [adjusted,anchor,ite_eq_right (real _ m),done _ m]
    refine .more ?_ ?_
    · intro i m
      have z := (clock i m).above_level (active i m) ((amount i m).trans_le b)
      rw [adjusted,anchor_size]
      by_cases a : mask i.val = true
      · rw [marker i m a,ite_eq_left a]
        exact Nat.succ_lt_succ (active _ m)
      rw [rawMark,ite_eq_right a] at z
      exact z.trans_le (Nat.le_add_right _ _)
    intro c y
    rw [adjusted_child active] at y ⊢
    refine (ih c y (D:=D-t) ?_ (fun _ h => marker _ h.1)
      (accept.sub (fun _ h => h.1))).change ?_
    · intro i h
      rw [← amount i h.1]
      exact (clock i h.1).down (active i h.1) ((amount i h.1).trans_le b)
    exact fun _ h => Or.inr (anchor_step mask x.root len _ (active _ h.1)).2.2

end Bound
end

/-! Assemble a stock from a compressed postorder file. The physical stack contains only the selected real heads. -/
section
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool} {u z : Fin n → Pile F}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}

namespace Bound

def binder (x : Refill.File F) (m : ℕ) (name : Mem ℕ) (b : Addr) (v : Fast.Ranges) :=
  atFile x v m name (tips m b name)

def issued (n m d : ℕ) (x : Refill.File F) (name : Mem ℕ) (b : Addr) (v : Fast.Ranges)
    (mask : Mem Bool) (M : Mem ℕ) : Stock F :=
  (((n,m),2*x.rows+1,n+d+1),
    (tab false n (fun i => decide (i < x.rows)), M, mask, Mark.reverseIndex b m),
    thaw (binder x m name b v) M)

theorem issued_labels (d : ℕ) :
    Stock.LabelsAt (issued n m d x name b v mask M) (Hubs.side (small n x.rows)) m d := by
  refine ⟨rfl,rfl,by change d+1 ≤ n+d+1;omega,by change n ≤ n+d+1;omega,?_⟩
  intro i
  change tab false n (fun i => decide (i < x.rows)) i.val =
    Hubs.side (small n x.rows) i
  rw [tab_in _ _ i.isLt,Hubs.side]
  simp

theorem issued_slots (d : ℕ) :
    IndexStack.used (issued n m d x name b v mask M).2.2 =
      IndexStack.used (library x m name b) := by
  rw [IndexStack.used,IndexStack.used]
  have t : (issued n m d x name b v mask M).2.2.1 = (library x m name b).1 :=
    cold_size (binder x m name b v) M
  rw [t]

theorem issued_head (w : Spread x name τ b root) (d : ℕ)
    (g : Slim.Fits (binder x m name b v))
    (h : M j.val ≤ ((rekey x name).pile n x.count j).2.1) :
    (issued n m d x name b v mask M).saved j.val =
      ((massOf (small n x.rows),m),((library x m name b).2.1 j.val (M j.val)).head,
        (library x m name b).2.2) := by
  have t : x.rows ≤ n := w.setup.rows
  rw [massOf,small_card t]
  have r := cold_head (M:=M) (i:=j.val) g (j.isLt.trans_eq w.setup.width.symm) h
  exact congrArg (fun u => ((2*x.rows+1,m),u,(library x m name b).2.2)) r

/-! The preserved page set and one head are sufficient to reissue an ordinary subregion. -/
theorem archived_slots {W : Finset (Fin n)}
    (v : Badge α₀ (IndexStack.memory l₀ W s) s p u j L Y)
    (past : Past u π p j L) (e : ∀ i ∈ L, c.mark i.val = (u i).2.1)
    (pos : ∀ i ∈ L, 0 < (u i).2.1)
    (cells : Retained c u z L) (wide : ¬TwoAxes L)
    (lim : n ≤ 4*(massOf W+m+1))
    (rows : Bands.rows γ L = L.toFinset ∩ W)
    (storage : IndexStack.used c.2.2 = IndexStack.used l₀)
    (link : c.saved j.val = ((massOf W,m),(l₀.2.1 j.val (u j).2.1).head,l₀.2.2)) :
    Archived c α₀ γ s π z j L p u Y := by
  obtain ⟨_,w⟩ := witness v.item ((wide_card v.shelf.held v.shelf.other).mpr wide)
  refine ⟨fun i a => (pos i a).trans_eq (e i a).symm,e,cells,past,
    v.weaken (fun _ _ _ _ _ _ _ _ => trivial),?_⟩
  rw [link,rows,storage]
  exact w.closed lim

theorem Spread.archive (w : Spread x name τ b root)
    (g : Slim.Fits (binder x m name b v))
    (r : CertifiedAt x τ name b k j L)
    (time : k < x.count)
    (visible : Recording.label τ (root j) = Recording.label τ j)
    (wide : ¬TwoAxes L)
    (level : ∀ i ∈ L, M i.val = (x.pile n (k+1) i).2.1)
    (pos : ∀ i ∈ L, 0 < M i.val)
    (same : ∀ i ∈ L, z i = x.pile n x.count i)
    (fees : ∀ i ∈ L, π i = x.table.2 i.val) (mask : Mem Bool) (d : ℕ) :
    ∃ p Y, Archived (issued n m d x name b v mask M) (ticket τ) (Hubs.side (small n x.rows))
      (tones n x.rows) π z j L p (x.pile n (k+1)) Y := by
  obtain ⟨p,Y,past,tag⟩ := r
  have e := tag.shelf.held
  have a : M j.val ≤ ((rekey x name).pile n x.count j).2.1 := by
    rw [File.pile,cell_eq (w.align visible),level _ e]
    exact Fast.depth_mono x j.val time

  refine ⟨p,Y,archived_slots tag ?_ level (fun i h => (pos _ h).trans_eq (level i h)) ?_ wide
    w.setup.limit (rows_of_side _ _) (issued_slots d) ?_⟩
  · intro i h
    rw [fees _ h]
    exact past i h
  · intro i h q u
    rw [same _ h]
    exact (Fast.read_kept (x:=x) (i:=i.val) time
      (show q < (x.pile n (k+1) i).2.1 from u.trans_eq (level _ h))).symm
  rw [issued_head w d g a,level _ e]

end Bound

/-! Issue fresh bottom indices from the new arrays and keep the active virtual marker at its own deposit. -/
section
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)}
namespace Bound

def choice (n D t : ℕ) (mask : Mem Bool) (pile : Mem (Pile F)) :=
  tab 0 n (fun i => stopDepth D t mask i (pile i))

def marksAt (n D t : ℕ) (mask : Mem Bool) (x : Refill.File F) :=
  choice n D t mask x.towers

theorem picked (u : x.width = n) (i : Fin n) :
    marksAt n D t mask x i.val =
      stopDepth D t mask i.val (x.pile n x.count i) := by
  rw [marksAt,choice,tab_in _ _ i.isLt,File.towers,tab_in _ _ (i.isLt.trans_eq u.symm),
    File.line,tab_in _ _ (i.isLt.trans_eq u.symm)]
  rfl

theorem marked_one (u : x.width = n) (w : mask i.val = true) :
    marksAt n D t mask x i.val = 1 := by
  rw [picked u,stopDepth,ite_eq_left w]

theorem marked_real (u : x.width = n) (w : mask i.val ≠ true) :
    marksAt n D t mask x i.val ≤ (x.pile n x.count i).2.1 := by
  rw [picked u,stopDepth,ite_eq_right w]
  exact Nat.sub_le _ _

theorem anchored_bottom (i b t d : ℕ) (h : Pile F) :
    (seedPath i b t d h).2.2 0 = (virtualPile F i b 0).2.2 0 := by
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    rw [seedPath_succ,Pile.add]
    dsimp only
    rw [store_other _ _
      (show 0 ≠ (seedPath i b t d (Pile.pop h)).2.1 by rw [seedPath_height];omega)]
    exact ih _

theorem selected_after (u : x.width = n) (q : TrueDepth (x.pile n x.count i))
    (w : mask i.val ≠ true)
    (p : 0 < marksAt n D t mask x i.val) :
    4*D+t < through (x.pile n x.count i) (marksAt n D t mask x i.val) := by
  rw [picked u,stopDepth,ite_eq_right w] at p ⊢
  exact (first_window q _).crossed p.ne'

def deck (n m d D t : ℕ) (x : Refill.File F) (name : Mem ℕ) (b : Addr)
    (v : Fast.Ranges) (mask : Mem Bool) :=
  issued n m d x name b v mask (marksAt n D t mask x)

def shows (x : Refill.File F) (n : ℕ) (mask : Mem Bool) (len : Mem ℕ) :=
  adjusted n mask x.root len (x.pile n x.count)

end Bound
end

end

end

end NR53.Branched.Rescan.Period
