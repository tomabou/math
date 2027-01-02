import NR53.WideLabSurveyReuses
import NR53.WideLabUpperWaveMove
import NR53.WideLabSurveyOccurs
import NR53.RestitchSync
import NR53.WideLabUpperRate
import NR53.WideLabSurveySpotCost
import NR53.WideLabUpperSurvey

/-! The uncropped logical ordering has the same selected records as the implemented session. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
namespace Wave
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

section
open Refill Spin.Crop Restitch

/-- A proof-only layout keeps the prescribed deletions outside the active part. -/
def entire (x : Wave F) : Shrink F :=
  (Restart.sort (fun _ => true) x.answer.1.1.1.2.1 x.width,x.answer.1)

abbrev allWidth (x : Wave F) := x.entire.width

theorem Next.ordered (g : Next x c root ρ π q s P₁ A₁ C H) :
    ∃ e : Fin x.allWidth ↪ Fin x.width,
      Assign x.entire.1 e s ∧ Function.Surjective e := by
  obtain ⟨e,v,u⟩ := Restart.sorted (fun _ => true) x.answer.1.1.1.2.1 x.width
  have f : (fun i : Fin x.width => x.answer.1.1.1.2.1 i.val) = s := funext g.clear.color
  rw [f] at v
  exact ⟨e,v,fun i => (u i).mpr rfl⟩

def allKeys (x : Wave F) : Mem ℕ :=
  tab 0 x.allWidth (fun i => x.entire.pos (x.answer.2.1 (x.entire.label i)))

def unfolded (x : Wave F) := file x.entire x.allKeys

theorem Next.expanded (g : Next x c root ρ π q s P₁ A₁ C H)
    {e : Fin x.allWidth ↪ Fin x.width}
    (v : Assign x.entire.1 e s) (u : Function.Surjective e)
    (partners : Partners c.zone) (pr : Priority x.unfolded x.allWidth) :
    (Refill.tag x.unfolded x.allWidth).Span 0 x.unfolded.count Set.univ ∧
    ∀ m < x.unfolded.count, TraceRun.LinkAt x.unfolded x.allWidth m := by
  choose φ t using (fun i => u (root (e i)))
  have r : ∀ i, e i ∈ c.hidden → e (φ i) = ρ (e i) :=
    fun i m => (t i).trans (same_hidden g.labels m)
  have key (i : Fin x.allWidth) : x.unfolded.root i.val = (φ i).val := by
    change x.allKeys i.val = _
    rw [allKeys,tab_in _ _ i.isLt,v.addr,g.names,← t]
    exact v.pos _
  have room : c.zone ⊆ Set.range e := fun i _ => u i
  have t₀ := g.tape
  have v₀ := g.leaves
  rw [← g.fees] at t₀ v₀
  obtain ⟨d,Q,G,y,z,_,_⟩ := v.upperBuild g.clear room t₀ g.length g.display.cross rfl r
  have a := g.labels.restrict y t r
  have b := y.fits v₀ room
  have w : signs s ∘ e = tones x.allWidth x.entire.rows := by
    change signs (s ∘ e) = _
    rw [v.rows_first];rfl
  erw [w,← v.fees] at b
  have pp : Partners d.zone := by
    intro i h
    obtain ⟨k,l,v⟩ := partners _ (mt y.full.mem.mpr h)
    obtain ⟨j,rfl⟩ := u k
    exact ⟨j,mt y.full.mem.mp l,fun h => v (congrArg e h)⟩
  have num : x.unfolded.count = d.nodes := g.length.trans y.nodes.symm
  have m := z.kept.taped.span
  rw [zero_add,← num] at m
  refine ⟨⟨fun _ _ _ _ _ => Set.mem_univ _,m.active,m.nested⟩,?_⟩
  intro i l
  exact TraceRun.upper_links (x:=x.unfolded) z key a b (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro j h; omega) (z.kept.taped.built.surface (y.full.blank g.display.cross))
    pr pp (Nat.zero_le _) (by rwa [zero_add,← num])

/-! The actual postorder, before restriction, obeys the projection criterion. -/
section
variable (d : Ready x r c root ρ π p s P₀ A₀ A Δ W)

include d

theorem Ready.project (pair : Partners c.zone)
    {root' : Fin x.width → Fin x.width}
    (g : Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p (signs s) A₀ A
      w b t Z W q P₁ A₁ C H)
    (u : Next x c root' ρ' (twist (Z++W) π) q (switched s (Z++W)) P₁ A₁ C H)
    (ch : Chose Δ c.zone A₀ t) :
    ∃ e : Fin x.allWidth ↪ Fin x.width, Projected (x.job.session (Equiv.refl (Fin x.width))) (signs s) Z x.unfolded e c.zone := by
  classical
  have u₀ : Upper.Attached x.job (Equiv.refl (Fin x.width)) r c ρ π p (signs s) P₀ A₀ A Δ := d.attached
  obtain ⟨e,z,y⟩ := u.ordered
  have room : c.zone ⊆ Set.range e := fun i _ => y i
  let f := Equiv.refl (Fin x.width)
  have sl : Slots e (x.job.next f) (Refill.tag x.unfolded x.allWidth) := z.slots
  have w₀ (i) (v : i ∈ c.zone) : i ∉ W := fun h => d.outside _ h v
  have showAt (o) (h : o < x.job.count) : Appears (x.job.session f) o c.zone :=
    shown_upper g.saved.taped (Nat.zero_le _) (by rwa [zero_add,← u₀.length])
  have m : Played (x.job.next f) c.zone (twist (Z++W) π) := by
    refine ⟨_,_,rfl,?_,showAt⟩
    intro i v
    erw [u₀.readable.initial c.zone i v]
    unfold twist
    refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
    exact (show i ∈ Z++W ↔ i ∈ Δ from List.mem_append.trans ((or_iff_left (w₀ i v)).trans
      ((g.reversal.mask ch i).trans (and_iff_right v)))).symm
  have pr := m.transfer sl room (fun i _ => ((congrFun z.fees i).trans (congrFun u.fees _)))
  obtain ⟨current,links⟩ := u.expanded z y pair pr
  refine ⟨e,room,rfl,?_,fun o h => pass sl room (showAt _ h),current,links⟩
  intro i h
  have w : signs (switched s (Z++W)) ∘ e = tones x.allWidth x.unfolded.rows := by
    change signs ((switched s (Z++W)) ∘ e) = tones x.allWidth x.entire.rows
    rw [z.rows_first]; rfl
  rw [← w,Function.comp_apply,orientation]
  simp [twist,w₀ _ h,sideAt,onSide]

end

end

/-! All run-compression obligations from an actual nonempty exposed exchange. -/
section
open Refill Spin.Crop Restitch Postorder.Split
open Pages
variable (d : Ready x r c root ρ π p s P₀ A₀ A Δ W)

include d

theorem Ready.surveyed (pair : Partners c.zone)
    (h₀ : P₀ w b t y) (a : w+weight p W = 0)
    (h : vac (A.C (term F W.reverse * t)) ≠ 0) (ch : Chose Δ c.zone A₀ t)
    (unique : Z.Nodup) (m : ∀ i, i ∈ Z ↔ i ∈ Δ) :
    Surveyed x.job (Equiv.refl (Fin x.width)) (Pages.sides x.board.2.1 x.job) Z := by
  have b : Upper.Attached x.job (Equiv.refl (Fin x.width)) r c ρ π p (signs s) P₀ A₀ A Δ := d.attached
  obtain ⟨_,_,Y,_,_,_,_,_,g,u,_⟩ := d.act h₀ a h ch
  have mask (i) : i ∈ Y ↔ i ∈ Δ := (g.reversal.mask ch i).trans
    ⟨And.right,fun h => ⟨d.contained h,h⟩⟩
  have nz := (root_tight (b.tape.clean.build.good.sound.bound h₀).1 b.legal a h).1
  have q := b.survey h₀ nz ch unique m
  have s₀ : Pages.sides x.board.2.1 x.job = signs s := by
    change signs (fun i : Fin x.width => x.board.2.1 i.val) = _
    exact congrArg signs (funext d.values.color)
  rw [s₀]
  refine ⟨_,_,q,?_,?_⟩
  · intro i r f
    exact b.tape.same_rate (Nat.zero_le _) (by rwa [zero_add,← b.length]) f
  obtain ⟨e,r⟩ := d.project pair g u ch
  have w : Projected (x.job.session (Equiv.refl (Fin x.width))) (signs s) Z x.unfolded e c.zone := by
    refine ⟨r.room,r.count,?_,r.step,r.current,r.link⟩
    intro i z
    rw [r.paint i z,sideAt,sideAt,onSide,onSide]
    have h : e i ∈ {a | a ∈ Y} ↔ e i ∈ {a | a ∈ Z} := (mask (e i)).trans (m (e i)).symm
    by_cases z : e i ∈ {a | a ∈ Y}
    · rw [ite_eq_left z,ite_eq_left (h.mp z)]
    rw [ite_eq_right z,ite_eq_right (mt h.mpr z)]
  intro D e' cut len lag t u'
  exact w.reuses q t (u'.visible q t)

end

/-! Input with pile access and coefficient-free history. -/
section
open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}

structure Eligible (x : Wave F) (M : Mem (Pile F)) (D : ℕ) (Z : List (Fin x.width)) : Prop where
  sized : Capacity x
  valid : Pages.OpenInput x.board.2.1 x.job Z
  uses : Uses x.width x.job.1 M
  bounded : Pages.Compressed.Bounded M x.width D

theorem Ready.eligible (d : Ready x r c root ρ π p s P₀ A₀ A Δ W) (pair : Partners c.zone)
    (h₀ : P₀ w b t y) (a : w+weight p W = 0)
    (h : vac (A.C (term F W.reverse * t)) ≠ 0) (ch : Chose Δ c.zone A₀ t)
    (compact : Bands.Compact x.width x.board.2.1 x.job.1)
    (padded : Reduce.Peel.Padded x.width x.job.1)
    (uses : Uses x.width x.job.1 M) (bound : Pages.Compressed.Bounded M x.width D)
    (unique : Z.Nodup) (m : ∀ i, i ∈ Z ↔ i ∈ Δ) :
    Eligible x M D Z :=
  ⟨(capacity d h₀ a h ch).1,⟨d.surveyed pair h₀ a h ch unique m,compact,padded⟩,uses,bound⟩

def bareWave (x : Wave F) : Wave F :=
  ((x.1.1,(x.old.1,x.old.2.1,fun _ _ => 0)),x.2)

def inHand (x : Wave F) (M : Mem (Pile F)) := (x.bareWave,M)

abbrev operand (x : Wave F) : Pages.Operand F := (x.board.2.1,x.job)

def notes (x : Wave F) : Table := (Pages.update x.board.2.1 x.job).1
def mapAt (x : Wave F) : Mem ℕ := spots x.operand

/-! Read the page directory and the updated postorder in one paid program. -/
section
variable {J : Type*} {T : J → ℝ} {δ : ℝ}
variable (a : J → Wave F) (S : J → Mem (Pile F)) (L : J → ℕ)
  (Y : ∀ i, List (Fin (a i).width))
  (g : ∀ i, Eligible (a i) (S i) (L i) (Y i))
  (b₀ : Budget T) (w₀ : ∀ i, ((a i).width:ℝ) ≤ T i)
  (m : ∀ i, ((a i).height:ℝ)*(a i).width ≤ T i)
  (e : 0 < δ)
  (ar : ∀ i, archiveBill δ (a i).operand (Y i).length (L i) ≤ T i)

include g b₀ w₀ m e ar

theorem paid_archive :
    Paid F (fun i => (a i).inHand (S i))
      (fun i => ((a i).job.refreshed,(a i).notes,(a i).mapAt)) T := by
  let v := fun i => (a i).bareWave
  let z := fun i => (a i).operand
  have room : ∀ i, Capacity (v i) := fun i =>
    ⟨(g i).sized.old,(g i).sized.room,(g i).sized.same,(g i).sized.rows⟩
  have r : Paid F (fun i => (a i).inHand (S i)) (fun i => (thin (z i),S i)) T :=
    (Paid.input.fst.fst.fst.fst.snd.fst.pair
      (Paid.input.fst.seq (paid_job v b₀ w₀ room m))).pair Paid.input.snd
  have s := r.seq ((survey_paid_from_piles e z Y (fun i => (g i).valid) S L
    (fun i => (g i).uses) (fun i => (g i).bounded)).mono ar)
  have t := r.seq ((survey_guide_from_piles e z Y (fun i => (g i).valid) S L
    (fun i => (g i).uses) (fun i => (g i).bounded)).mono ar)
  exact s.fst.pair (s.snd.pair t)

end

end

/-! Extract the two boards with a variable source of postorder updates. -/
section
variable {J : Type*} {T : J → ℝ} (a : J → Wave F) (b₀ : Budget T)
  (w₀ : ∀ i, ((a i).width:ℝ) ≤ T i)
  (d : ∀ i, Capacity (a i)) (m : ∀ i, ((a i).height:ℝ)*(a i).width ≤ T i)
variable {Y : Type} {z : J → Y}
  (view : Paid F z (fun i => (a i).bareWave) T)

include b₀ w₀ d m view

theorem paid_sheet
    (fl : Paid F (fun i => (a i).flipArg) (fun i => Flip.run (a i).flipArg) T)
    (jo : Paid F z (fun i => (a i).job.refreshed) T) :
    Paid F z (fun i => (a i).answer) T := by
  let u := fun i => (a i).bareWave
  have v := Fixed.var (F:=F) (X:=Wave F)
  have p := v.fst.fst.fst.fst.pair (v.snd.fst.fst.pair
    (v.snd.fst.snd.pair v.snd.snd.fst))
  let y := fun i => (a i).current
  have e : Paid F z y T := view.seq ((p.paid u b₀).pair ((paid_flipArg u b₀ w₀).seq fl))
  have k (i) : ((visible (y i)).1:ℝ) ≤ (a i).height := Nat.cast_le.mpr (d i).rows
  have g (i) : ((y i).2.1:ℝ) = (a i).width := congrArg Nat.cast (d i).same
  have z (h) := e.seq (paid_prune h y b₀ (fun i => (g i).trans_le (w₀ i))
    (fun i => (k i).trans ((Nat.cast_le.mpr (d i).room).trans (w₀ i)))
    (fun i => by rw [g];exact (mul_le_mul_of_nonneg_right (k i)
      (Nat.cast_nonneg _)).trans (m i)))
  exact (((z false).pair (view.seq (paid_raised u b₀ w₀))).pair
    jo).pair ((view.seq (paid_nextLabels u b₀ w₀)).pair (z true))

end

end Wave

end NR53.Branched.UpperFile
