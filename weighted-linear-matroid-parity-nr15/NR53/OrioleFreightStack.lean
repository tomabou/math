import NR53.OrioleScreenEntry
import NR53.InitLabPeriodShipping
import NR53.OrioleMateBoundary
import NR53.OrioleRootExterior
import NR53.InitLabPeriodStack
import NR53.InitLabPeriodArrangedRun

/-! Use the normalized board and its actual packed fee array. Isolate external addresses before asking for the upper move. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}
open NR53.Branched.UpperFile Ordinary Recovery.Extract Substitute.Pool
variable {u₀ : Mem ℕ} {y₀ : Tableau F} {r : ℕ} {l : Answer} {b : Addr}
  {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {k₀ : ℕ}
  {e₀ : ↥(chosen r l.2) → Fin n} {v : Recovery.Extract.Readout F} {o : NR53.Interval.Request F}
  {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}
open Packing
variable {opt : ℕ × ℕ × Bool} {machine : Stock.Engine F k₀ δ}
  {q : Selection r} {ℓ : Layout m q n} {T₁ : Set (Fin n)}
open NR53.Interval
variable {N₀ K₀ : ℕ} {E₀ E₁ Z : Selection m} {a₀ : Stock.Launch F}

section
variable {μ : Fin n → Fin n} {peel : Reduce.Peel.State F}
open Repair.Actual
open Repair.Actual.Gauge
variable {board : Flip.Board F}

def primed (n : ℕ) (board : Flip.Board F) (peel : Reduce.Peel.State F)
    (u₀ : Mem ℕ) (c : Stock F) :=
  waveAt n board peel ((u₀,c.virtual),noneChosen,noneChosen)

theorem Shorn.primed
    (h : Shorn w c a μ π p (signs γ) L A C D z peel X P A₀)
    (v : Alt D) (legal : Legal p (signs γ) (matrixForm v))
    (ok : Flip.Encodes board C γ) (side : ∀ i, γ (μ i) = γ i)
    (names : ∀ i, u₀ i.val = (isolate L w.root i).val)
    (outside : ∀ i ∉ L, c.virtual i.val ≠ true)
    (fixed : ∀ i, w.root (w.root i) = w.root i)
    (cl : ∀ i ∈ L, w.root i ∈ L) :
    Wave.Ready (Period.primed n board peel u₀ c) false X (isolate L w.root) w.root
      (rawFee n peel.2.2) p γ P A₀ (matrixForm v) ∅ [] := by
  have e := h.projected ok v side
  have labels (i : Fin n) : c.virtual i.val = true ↔ i ∈ X.hidden := by
    rw [h.lower.cuts,h.cover]
    exact ⟨fun v => ⟨Classical.byContradiction (fun z => outside i z v),v⟩,And.right⟩
  exact ⟨h.tape,h.length,h.lower.uniform,legal,h.openAt v,
    ⟨rfl,e.color,e.row,e.alt,e.graded⟩,fun _ => rfl,names,labels,
    fun _ => iff_of_false Bool.false_ne_true id,
    fun _ => iff_of_false Bool.false_ne_true List.not_mem_nil,by simp,by simp,Set.empty_subset _,
    isolate_fixed fixed,isolate_labels h.lower.labels h.cover.subset cl,h.lower.fees,h.lower.lasts⟩

/-! The compressed postorder accepts the very same decoded real and virtual selection as the raw postorder. -/
theorem Shorn.pivot
    (h : Shorn (Mark.mixed m b u₀ root shape span₀) c a μ π p (signs γ) L
      (Use Q₀ S₀) C D z peel X P A₀)
    (q : Parallel P (Recover.forget (Use Q₀ S₀)))
    (h₀ : Alt D) (legal : Legal p (signs γ) (matrixForm h₀))
    (ok : Flip.Encodes board C γ) (side : ∀ i, γ (μ i) = γ i)
    (names : ∀ i, u₀ i.val = (isolate L root i).val)
    (outside : ∀ i ∉ L, c.virtual i.val ≠ true)
    (fixed : ∀ i, root (root i) = root i)
    (cl : ∀ i ∈ L, root i ∈ L)
    (units : ∀ i, b.2.2 i.val.val = (e₀ i).val)
    (away : ∀ i, e₀ i ∉ L)
    (sol : Residual k₀ o (m+n) r l R S₀ e₀ p s (matrixForm h₀) Q₀ t₁.keys.fee v) :
    let x := Period.primed n board peel u₀ c
    Wave.Requesting (x.attach m r b l v) false X (isolate L root) root (rawFee n peel.2.2)
      p γ P A₀ (matrixForm h₀) (Wave.chosenSet x m b v) (removed e₀ (chosen r v.2.2)) := by
  rw [forget_use] at q
  have y := h.primed h₀ legal ok side names outside fixed cl
  have ch := h.choices
  rw [← h.cover] at away ch
  have remote : ∀ i ∉ X.zone, isolate L root i = i := by
    intro i m
    exact ite_eq_right (show i ∉ L by rwa [← h.cover])
  exact y.feed remote units away sol q ch

end

/-! A virtual tag cannot represent a two-axis fibre. Its actual saved bottom node is a long card, even after following all intermediate levels. -/
theorem LongCard.low (v₀ : LongCard c t₁ s p u j L) (e : i ∈ L) :
    savedName (u i) j.val 0 = j.val := by
  obtain ⟨t,_,y⟩ := v₀.full
  have g : (u i).2.1 = 1 := (y i e).height
  rw [savedName,g,ite_eq_right (by decide),(y i e).cells _ (by omega)]
  simp [virtualPile,Pile.add,blankPile]

theorem Depicted.large (v₀ : Depicted c t₁ s p u j L A)
    (a : RealPins c t₁) (d : CorrectDepth u L)
    (e : i ∈ L) (b₀ : bottomFlag c u j i = true) :
    ¬TwoAxes {k : Fin n | k ∈ L ∧ savedName (u k) j.val 0 = savedName (u i) j.val 0} := by
  induction v₀ with
  | @pair p u j L id h other z role =>
    have b : 0 = (u i).2.1 := ((d i e).head.mp (z i e)).symm
    rw [bottomFlag,savedName,ite_eq_left b] at b₀
    exact (a _ _ role b₀).elim
  | cut y =>
    rintro ⟨k,l,v⟩
    exact y.wide ⟨k,l,fun i₀ m => v i₀ ⟨m,(y.low m).trans (y.low e).symm⟩⟩
  | @node p u j L B t A Q h k w₀ l b pts info lower same place valid _ _ ih =>
    have z := info.child _ e
    rw [bottom_eq pts e] at b₀
    rintro ⟨a,b,q⟩
    apply ih _ z (d.lower pts info z) rfl b₀
    refine ⟨a,b,?_⟩
    rintro l ⟨y,r⟩
    have f := info.subset _ z y
    exact q l ⟨f,(bottom_before pts f y).trans (r.trans (bottom_before pts e (b:=B.pin i) rfl).symm)⟩

/-! The boundary width condition follows from the original shelves and the saved virtual flag, with no independent size certificate. -/
namespace Stock

theorem Traceable.large
    (q : Traceable R S₀ x₀ c t₁ b u₀ root y₀)
    (v₀ : c.Present x₀ R (columns n x₀) d m N)
    (j₁ : Multiple δ p₀ H N d c x₀ t₁ (columns n x₀) R S₀ Q₀) (i)
    (h : c.virtual i.val = true) : ¬TwoAxes (part root (root i)) := by
  have mem : R.ofAxis i ∈ S₀ := Classical.byContradiction fun z => q.outside _ z h
  obtain ⟨sh,sp,ca⟩ := q.casting
  have flag : bottomFlag c (piles n x₀) (Wedge.home R i) i = true := by
    rw [bottomFlag,q.pins i mem]
    exact (ca.marks i).symm.trans h
  have su := (j₁.data _ mem).depicted.large (i:=i) ca.real (fun j _ => v₀.depth_valid j) rfl flag
  rintro ⟨a,t,u⟩
  apply su
  refine ⟨a,t,?_⟩
  rintro k ⟨hk,z⟩
  have e : R.ofAxis k = R.ofAxis i := hk
  have hh : Wedge.home R k = Wedge.home R i := congrArg R.hub e
  apply u k
  apply Fin.ext
  rw [← q.pins k (show R.ofAxis k ∈ S₀ from e.symm ▸ mem),hh]
  exact z.trans (q.pins i mem)

end Stock

/-! Read the small compressed representation from a traceable untrimmed state. Both its tags and its raw exterior values come from the same posted directory. -/
section
variable {μ : Fin n → Fin n} {peel : Reduce.Peel.State F}
open Repair.Actual
open Repair.Actual.Gauge
variable {board : Flip.Board F}

namespace Stock

set_option maxHeartbeats 520000 in
theorem Traceable.repack [NeZero n]
    (q : Traceable R S₀ x₀ c t₁ b u₀ root y₀)
    (v₀ : c.Present x₀ R (columns n x₀) d m N)
    (j₁ : Multiple δ p₀ H N d c x₀ t₁ (columns n x₀) R S₀ Q₀)
    (cfg : Casts (Mark.mixed m b u₀ root shape span₀) c t₁
      (leafPrice n (c.strip x₀)) (Front.paint n x₀.1.1))
    (t : Phys.View C root (piles n x₀) (Wedge.home R) D₀.B f) :
    ∃ μ Y P A₀, Shorn (Mark.mixed m b u₀ root shape span₀) c (Wedge.home R) μ
        (leafPrice n (c.strip x₀)) (axisPrice n x₀) (signs (columns n x₀))
        (scope R S₀) (Use Q₀ S₀) C D₀.B (Roll.layer (c.strip x₀))
        (Observed.stack n (c.strip x₀)) Y P A₀ ∧
      Parallel P (Recover.forget (Use Q₀ S₀)) ∧
      (∀ i, columns n x₀ (μ i) = columns n x₀ i) ∧
      (∀ i : Fin n, c.virtual i.val = true → μ i = i) ∧
      (∀ i ∉ scope R S₀, μ i = i) := by
  obtain ⟨pieces,w₀⟩ := q.branches
  obtain ⟨X,P,A₀,r,u⟩ := j₁.screen w₀ v₀ cfg t q.pins q.outside q.still
  have y := Mark.boundary r.lower r.cover cfg q.fixed
    (fun i => (view_closed t q.fixed i).mpr) (q.large v₀ j₁)
  obtain ⟨Y,Q,A₁,d,p⟩ := r.project u y j₁.odd
  refine ⟨Mark.partner X root,Y,Q,A₁,d,p,?_,?_,?_⟩
  · exact Mark.partner_side (γ:=columns n x₀) r.lower
  · exact fun i h => Mark.partner_virtual r.lower h
  exact fun i h => Mark.partner_out (show i ∉ X.zone by rwa [r.cover])

/-! Issue the normalized reversal request, preserving the address of each exposed singleton and the certified length of the new tape. -/
set_option maxHeartbeats 630000 in
theorem Traceable.launch [NeZero n]
    (q : Traceable R S₀ x₀ c t₁ b u₀ root y₀)
    (v₀ : c.Present x₀ R (columns n x₀) d m N)
    (j₁ : Multiple δ p₀ H N d c x₀ t₁ (columns n x₀) R S₀ Q₀)
    (units : ∀ i, b.2.2 i.val.val = (e₀ i).val)
    (away : ∀ i, e₀ i ∉ scope R S₀)
    (sol : Residual k₀ o (m+n) r l (startHubs R x₀.1.1) S₀ e₀
      (axisPrice n x₀) (Front.paint n x₀.1.1) (matrixForm D₀.form) Q₀ t₁.keys.fee v) :
    let z := Observed.stack n (c.strip x₀)
    let x := primed n y₀.1 z u₀ c
    ∃ Y : Upper (Fin n), ∃ P A₀, Y.zone = scope R S₀ ∧
      Wave.Requesting (x.attach m r b l v) false Y (isolate (scope R S₀) root) root (rawFee n z.2.2)
        (axisPrice n x₀) (columns n x₀) P A₀ (matrixForm D₀.form)
        (Wave.chosenSet x m b v) (removed e₀ (chosen r v.2.2)) ∧
      Reduce.Peel.Trace n (extract (Roll.layer (c.strip x₀))) z.1 ∧ z.1.1 = Y.nodes := by
  obtain ⟨pieces,w₀⟩ := q.branches
  obtain ⟨_,_,cfg⟩ := q.casting
  obtain ⟨_,_,t,j⟩ := q.matrix
  obtain ⟨μ,Y,P,A₀,d₀,p,side,_,_⟩ := q.repack v₀ j₁ cfg t
  have legal : Legal (axisPrice n x₀) (signs (columns n x₀)) (matrixForm D₀.form) :=
    fun i => (w₀.root.priced i).lower
  exact ⟨Y,P,A₀,d₀.cover,Shorn.pivot (γ:=columns n x₀) (t₁:=t₁) (R:=startHubs R x₀.1.1)
    d₀ p D₀.form legal j side q.owners q.outside q.fixed
    (fun i m => (view_closed t q.fixed i).mp m) units away sol,d₀.trace,d₀.length⟩

end Stock

/-! The reader uses the very same trimmed cabinet as the reversal. The size and depth checks refer to the old cabinet and its locked prefix. -/
section
open Repair Phys.Reader.Collect.Splitter
variable {r₀ h : ℕ} {old : Cabinet F} {ρ : Fin n → ℕ}
  {flags : WaveFlags}
namespace Stock

structure Background (n N d r₀ : ℕ) (c : Stock F) (x : Cabinet F) : Prop where
  record : ∃ y, Prior n N c y x
  lock : ∃ h t ρ, Locked h t (fun i : Fin n => c.mark i.val) ρ x ∧ t < h+2 ∧ 5*h+2 ≤ d
  low : d ≤ 100*(N+1)
  span : n ≤ N
  ordered : Arranged n c x
  sums : ∀ i : Fin n, Pile.Sums i.val (piles n x i)
  rank : rowCount (columns n x) ≤ r₀
  pos : 0 < r₀
  high : r₀ ≤ N

def preparedWave (n : ℕ) (c : Stock F) (x₀ : Cabinet F) (board : Flip.Board F)
    (flags : WaveFlags) :=
  waveAt n board (Observed.stack n (c.strip x₀)) flags

theorem columns_rows (n : ℕ) (x₀ : Cabinet F) :
    columns n x₀ = rowBits n x₀.1.1.1.1.1.2 := by
  change Hubs.side (small n x₀.1.1.1.1.1.2) = _
  ext i
  simp [Hubs.side,small,rowBits]

theorem Stage.shipping
    (h : Stage R x₀ c t₁ b u₀ root y₀ g₀ q₀ r l e₀ opt H N d)
    (w : Background n N d r₀ c x₀)
    (j₁ : Multiple δ p₀ H N d c x₀ t₁ (columns n x₀) R (others R g₀) Q₀)
    (tr : Reduce.Peel.Trace n (extract (Roll.layer (c.strip x₀))) (Observed.stack n (c.strip x₀)).1)
    (flags : WaveFlags) :
    let x := preparedWave n c x₀ y₀.1 flags
    c.1.1.1 = n ∧ Dispatch ((c,x₀),y₀.1,flags) r₀ (H+2) d N ∧
    Wave.Stock x (columns n x₀) (Uncut.thin (c.strip x₀)).2
      (Roll.depth (Roll.layer (c.strip x₀))) r₀ N ∧
    Stature n (Bands.colors n x.board.2.1) (H+2) d x.job.1 := by
  obtain ⟨pieces,z⟩ := h.image.branches
  obtain ⟨_,_,cfg⟩ := h.image.casting
  obtain ⟨_,_,t,j⟩ := h.image.matrix
  have q := j₁.staged z h.display cfg t h.image.pins h.image.outside h.image.still
  obtain ⟨old,v⟩ := w.record
  obtain ⟨h₀,t₀,ρ,l,u,b⟩ := w.lock
  have a := (sides_count n x₀).trans_le w.rank
  have g := h.grant
  rw [columns_rows] at a j g ⊢
  have e := g.dispatch_of_arranged q z v l u b w.low w.span w.ordered w.sums j a flags
  exact ⟨q.width,e,e.ready q.width j w.pos w.high tr (wave_length_of_arranged q z w.ordered tr)⟩

end Stock
end

end

end NR53.Branched.Rescan.Period
