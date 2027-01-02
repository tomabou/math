import NR53.SparsePressDirectory
import NR53.PageSerialBare
import NR53.RestitchResumed
import NR53.SparsePressResumed
import NR53.SparsePressJoint
import NR53.UncutResetValid
import NR53.SparsePressPacket
import NR53.ThinRunView
import NR53.ThinRunInput
import NR53.UncutResetDirect
import NR53.SparsePressControl
import NR53.SparsePressThinned

/-! Recover the pre-crop ordering directly from the normalized bare job. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}
variable {m₀ : Bool} {t : Replace.Packet F}
open Postorder
variable {D Y : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {u₀ : Fin n ≃ Fin Y.width}
  {Z W : List (Fin n)} {cut len : ℕ → ℕ} {lag : Grid ℤ}
open Postorder.Split
variable {ι : Type*} {δ : ℝ} {Y₀ : Sheet F}
open Pages.Compressed Phys.Reader.Collect.Balance

def finalRanks (y : Sheet F) := (Heavy.run (compileJob (normInput y)).rankInput).2.1

def consistent (y : Sheet F) := (sent y).1.size = (compileJob (normInput y)).width

theorem consistent_sheet : consistent (sheet r p z v l u x) := rfl

theorem final_ranks_eq (y : Sheet F) (e : consistent y) :
    (Heavy.run (footage (sent y).1.size (copy (sent y)).1)).2.1 = finalRanks y := by
  let D := compileJob (normInput y)
  have g : footage (sent y).1.size (copy (sent y)).1 = D.rankInput :=
    Prod.ext (Prod.ext rfl e) (Restitch.masks_next D)
  rw [g];rfl

set_option maxHeartbeats 1400000 in
theorem paid_ranks_given (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (U : ι → ℝ) (C : ι → ℕ) (p₀ : Budget U)
    (c₀ : ∀ i, (compileJob (normInput (a i))).count ≤ C i)
    (y₀ : Paid F a (fun i => sparseInput (a i)) U) :
    Paid F a (fun i => finalRanks (a i)) (fun i => priceWithPiles δ (a i) (U i) (C i)) := by
  let B := fun i => priceWithPiles δ (a i) (U i) (C i)
  let D := fun i => (a i).1.1.1.1.1.2
  let J := fun i => normInput (a i)
  let M := fun i => compileJob (J i)
  let V := fun i => revisionTime (9/4+δ) (D i) (J i).1
  let W := fun i => sparsePrice δ (M i).width (C i) (D i) (2*D i) (ceiling (a i))
  have hs : (2:ℝ) < 9/4+δ := by linarith
  have w (i) : Sized (J i).1 (D i) := (g i).1.1
  have r (i) : 0 ≤ V i := zero_le_one.trans (fieldsFit hs.le (w i)).1
  have s (i) : 0 ≤ W i := zero_le_one.trans (price_min ..)
  have u := p₀.nonneg
  have p (i) : U i ≤ B i := le_add_of_nonneg_right (add_nonneg (r i) (s i))
  have q (i) : V i ≤ B i := le_add_of_nonneg_of_le (u i) (le_add_of_nonneg_right (s i))
  have t (i) : W i ≤ B i := le_add_of_nonneg_of_le (u i) (le_add_of_nonneg_left (r i))
  have e := Paid.input (F:=F) (a:=a) (T:=B)
  have b := y₀.mono p
  have y := b.seq ((pay_compile (fun i => sparseInput (a i)) (d₀:=D) hs.le w).mono q)
  let O : ι → Pages.Operand F := fun i => ((a i).2.2.1.2.1,M i)
  choose Z hz using fun i => (g i).1.2
  have v := Pages.Compressed.paid_order h O Z (fun i => (hz i).1) (fun i => ceiling (a i))
  have p (i) : archiveBill δ (O i) (Z i).length (ceiling (a i)) ≤ W i :=
    price_mono h le_rfl (c₀ i) (hz i).2.1.le (hz i).2.2 le_rfl
  exact (e.snd.snd.fst.snd.fst.pair y).seq
    (v.mono (fun i => (p i).trans (t i)))

theorem paid_final_ranks (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) :
    Paid F a (fun i => finalRanks (a i)) (fun i => pressTime δ (a i)) :=
  paid_ranks_given h a g _ _ (fun i => (open_bounds (a i)).1)
    (fun i => direct_size (a i).1 (a i).2.2) (paid_input a l)

/-! Crop the final permutation and stably rerank the surviving axes in linear time. -/
section
open Nested
variable {T₀ : ι → ℝ}

theorem pay_cropped (z : ι → CropInput F) (b : Budget T₀)
    (m : ∀ i, ((z i).2.width:ℝ) ≤ T₀ i)
    (r : ∀ i, (((z i).1+1:ℕ):ℝ) ≤ T₀ i) :
    Paid F (fun i => (z i,(Heavy.run (footage (z i).1 (z i).2)).2.1))
      (fun i => newOrder (z i).1 (z i).2) T₀ := by
  have l := Fixed.var (F:=F) (X:=CropInput F × Mem ℕ)
  have w := Fixed.var (F:=F) (X:=(CropInput F × Mem ℕ) × ℕ)
  let a := fun i => (z i,(Heavy.run (footage (z i).1 (z i).2)).2.1)
  have e := Paid.input (F:=F) (a:=a) (T:=T₀)
  have d := l.fst.snd.fst.fst.fst.payTab (.num 0)
    (w.fst.snd.get (w.fst.fst.snd.fst.snd.fst.get w.snd)) a b m
  exact ((e.fst.snd.fst.fst.fst.pair e.fst.fst).pair d).seq (Seats.paid _ b m r).snd.fst

theorem paid_rank_sparse (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) (q : ∀ i, usable (a i)) (e : ∀ i, consistent (a i)) :
    Paid F a (fun i => rank (a i)) (fun i => afterTime δ (a i)) := by
  let z := fun i => ((sent (a i)).1.size,(copy (sent (a i))).1)
  have room := fun i => after_room h (g i).1
  have b : Budget (fun i => afterTime δ (a i)) := fun i => (time_pos h (g i).1).trans (room i).1
  have r := ((paid_final_ranks h a g l).mono (fun i => (room i).1)).congr
    (fun i => (final_ranks_eq _ (e i)).symm)
  have y := (paid_along_sparse h a g l).mono (fun i => (room i).1)
  have c := (paid_handed h a g l q).fst.fst.fst
  have w : Paid F a z (fun i => afterTime δ (a i)) := y.fst.fst.fst.fst.pair c
  refine (w.pair r).seq (pay_cropped z b (fun i =>
    (le_add_of_nonneg_right zero_le_one).trans (visit_room_after h (g i).1)) ?_)
  intro i
  apply le_trans _ (room i).2.1
  change (((sent (a i)).1.size+1:ℕ):ℝ) ≤ _
  rw [Nat.cast_add,Nat.cast_one,linear]
  gcongr
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

end

/-! Reuse the compressed fold to regenerate the last numerical grid of the cleaned tape. -/
section
open Contacts.Remap Contacts.Remap.Runs.Short
variable {σ : ℝ}

def finalWork (v : Labeled F) := Runs.fold (transcript (refolded v.1 v.2.1).1) v.2.1

theorem final_eq (v : Labeled F) :
    finalWork v = (((Runs.fold v.1.1.order v.2.1).1.1,
      (transcript (refolded v.1 v.2.1).1).1.2),(Runs.fold v.1.1.order v.2.1).2) := by
  rfl

theorem frame_room (h : 2 ≤ σ) (v : Labeled F) :
    frameCost (refolded v.1 v.2.1) ≤ reconstruction σ v.1.1 v.2.1 :=
  (mute_room v.1 v.2.1).trans (room_reconstruct h _ _).2.2.1

theorem short_bill (σ : ℝ) (x : Shrink F) (d : Table) :
    Contacts.Remap.bill σ (Runs.fold x.order d) ≤ reconstruction σ x d :=
  le_trans (le_add_of_nonneg_left (zero_le_one.trans (grid_pos x d)))
    (le_add_of_nonneg_right (zero_le_one.trans (stripe_pos x d)))

theorem final_room (v : Labeled F) (σ : ℝ) :
    Contacts.Remap.bill σ (finalWork v) ≤ reconstruction σ v.1.1 v.2.1 :=
  short_bill σ v.1.1 v.2.1

theorem pay_finalWork (P : ProductSpec F σ (fun n b => b ≤ n)) (h : 2 < σ)
    (v : ι → Labeled F) (g : ∀ i, Sound (v i).1.1 (v i).2.1 (v i).2.2) :
    Paid F v (fun i => finalWork (v i)) (fun i => reconstruction σ (v i).1.1 (v i).2.1) := by
  let U := fun i => reconstruction σ (v i).1.1 (v i).2.1
  let X : ι → Issue F := fun i => ((v i).1.1,(v i).2)
  have z := Paid.input (F:=F) (a:=v) (T:=U)
  have a := (z.fst.fst.pair z.snd).seq ((pay_fold X g).mono (fun i =>
    (Contacts.Remap.Runs.area_bill (Contacts.Remap.Runs.fold (X i).1.order (X i).2.1) h.le).trans
      (short_bill σ (X i).1 (X i).2.1)))
  have y := (paid_joint P h v g).seq
    ((pay_transcript (fun i => refolded (v i).1 (v i).2.1)).mono (fun i => frame_room h.le (v i)))
  exact ((a.fst.fst.pair y.fst.snd).pair a.snd).congr (fun i => (final_eq (v i)).symm)

/-! Finish the cleaned grid using the compressed data, with no full scan of every archive mask. -/
theorem final_from_short (P : ProductSpec F σ (fun n b => b ≤ n)) (h : 2 < σ)
    (v : ι → Labeled F) (g : ∀ i, Sound (v i).1.1 (v i).2.1 (v i).2.2) :
    Paid F v (fun i => depictsInput (refolded (v i).1 (v i).2.1)
      (Contacts.Remap.Runs.finalGrid (finalWork (v i))))
      (fun i => reconstruction σ (v i).1.1 (v i).2.1) := by
  let ys := fun i => refolded (v i).1 (v i).2.1
  let ws := fun i => finalWork (v i)
  have f := pay_finalWork P h v g
  have m := f.seq ((Contacts.Remap.Runs.pay_final P h ws).mono (fun i => final_room (v i) σ))
  exact ((paid_joint P h v g).pair m).seq ((pay_frame ys
    (fun i => Contacts.Remap.Runs.finalGrid (ws i))).mono (fun i => frame_room h.le (v i)))

theorem paid_sparse_grid (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) (q : ∀ i, usable (a i)) :
    Paid F a (fun i => grid (a i)) (fun i => afterTime δ (a i)) := by
  have v := (paid_handed h a g l q).fst
  exact v.seq ((final_from_short (square_product F δ h) (by linarith)
    (fun i => component (a i)) q).mono (fun i => (after_room h (g i).1).2.2))

end

/-! The thin projection preserves the normalized program, its capacity witnesses, and the complete pressed packet. -/
section
open Phys.Reader.Collect.Splitter (strip_extract probe_thin)

theorem control_archive (z : Depot F) : initialArchive (Window.control z) = initialArchive z :=
  strip_extract (unroll z)

theorem control_normal (a : Sheet F) : normInput (limited a) = normInput a := by
  simp only [normInput,normalized,limited,control_archive]
  rfl

theorem control_ceiling (a : Sheet F) : ceiling (limited a) = ceiling a := rfl

theorem control_backed (g : Backed Y₀) : Backed (limited Y₀) := by
  have h : PressOK (limited Y₀) := by
    rw [PressOK,control_normal]
    exact g.1
  rw [Backed,control_normal]
  refine ⟨h,?_,g.2.2⟩
  obtain ⟨q,t,f⟩ := g.2.1
  refine ⟨q,t,fun i => ?_⟩
  change Fits i (probe (Uncut.thinPile (Y₀.1.2 i.val))) 0 q
  rw [probe_thin]
  exact f i

theorem control_sparse (a : Sheet F) : sparseInput (limited a) = sparseInput a := by
  rw [sparseInput,control_normal];rfl

theorem control_press (a : Sheet F) : press (limited a) = press a := by
  rw [press,control_normal];rfl

theorem control_clips (a : Sheet F) : clips (limited a) = clips a := by
  rw [clips,control_normal];rfl

theorem control_sent (a : Sheet F) : sent (limited a) = sent a := by
  rw [sent,control_press];rfl

theorem control_marked (a : Sheet F) :
    (along (limited a),exceptions (limited a)) = (along a,exceptions a) := by
  simp only [along,control_sent,control_clips,exceptions,operand,control_normal]
  rfl

theorem control_price (a : Sheet F) (u : ℝ) (b : ℕ) :
    priceWithPiles δ (limited a) u b = priceWithPiles δ a u b := by
  rw [priceWithPiles,control_normal,control_ceiling]
  rfl

end

/-! Compute every marked record on the control projection, charging the original size and opening costs. -/
section
open Restitch

set_option maxHeartbeats 1000000 in
theorem control_full (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) :
    Paid F (fun i => limited (a i)) (fun i => (along (a i),exceptions (a i)))
      (fun i => pressTime δ (a i)) := by
  let U := fun i => openTime (a i)
  let N := fun i => tickets (a i).1
  have p : Budget U := fun i => (open_bounds _).1
  have b := fun i => control_backed (g i)
  have s := (control_input a l).congr (fun i => (control_sparse (a i)).symm)
  have r (i) : (compileJob (normInput (limited (a i)))).count ≤ N i := by
    rw [control_normal]
    exact direct_size _ _
  have e := paid_exchange h _ b U N p r s
  have m := paid_directory_given h _ b U N p r s
  have v := Fixed.var (F:=F) (X:=Sheet F × Pressed F × Table)
  have t := (v.fst.pair v.snd.fst).seq fixed_dispatch
  simp only [control_price] at e m
  have w : Budget (fun i => pressTime δ (a i)) := fun i => time_pos h (g i).1
  have z := (Paid.input.pair e).thenFixed (t.pair v.snd.snd) w
  exact (z.pair m).congr (fun i => control_marked _)

theorem control_handed (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) (q : ∀ i, usable (a i)) :
    Paid F (fun i => limited (a i)) (fun i => handed (a i)) (fun i => afterTime δ (a i)) := by
  have r := fun i => after_room h (g i).1
  have y := (control_full h a g l).mono (fun i => (r i).1)
  have t := y.fst.fst.seq ((pay_copy _).mono (fun i => (r i).2.1))
  have f : Paid F (fun i => limited (a i)) (fun i => component (a i)) (fun i => afterTime δ (a i)) :=
    t.pair (y.fst.snd.pair y.snd)
  exact f.pair (f.seq ((paid_joint (square_product F δ h) (by linarith)
    (fun i => component (a i)) q).mono (fun i => (r i).2.2)))

end

/-! Compute the actual resumed state on a thin incoming sheet. The outgoing stack is installed with its logarithmic reserve. -/
set_option maxHeartbeats 1500000 in
theorem control_snapshot (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Backed (a i))
    (l : ∀ i, runsReady (a i).1) (q : ∀ i, usable (a i)) :
    Paced F (fun i => limited (a i)) (fun i => ((resume (a i)).1,slotInput (a i)))
      (fun i => afterTime δ (a i)) (fun i => readFactor (a i)) := by
  let U := fun i => afterTime δ (a i)
  let Q := fun i => readFactor (a i)
  let z := fun i => limited (a i)
  have b : Budget U := fun i => (time_pos h (g i).1).trans (after_room h (g i).1).1
  have p := control_handed h a g l q
  have y := p.snd
  have d : Paid F z (fun i => directory (a i)) U := p.seq
    ((Fast.paid_ready (fun i => component (a i))).mono (fun i => tape_room_after h (g i).1))
  have w := Fast.Frozen.build_towers (fun i => Fast.parts (handed (a i)))
    (fun i => Fast.from_sheet (q i))
  have f := (d.paced Q).seq (w.mono (fun i => (Fast.time_le (component (a i))).trans
    ((Contacts.Remap.Runs.Short.tape_room _ _).2.1.trans (tape_room_after h (g i).1))))
  have v := d.seq (Fast.paid_headers _ b (fun i =>
    (le_add_of_nonneg_right zero_le_one).trans (visit_room_after h (g i).1)))
  simp only [fun i => (dir_valid (q i)).2.1,fun i => (dir_valid (q i)).2.2] at v
  have t := y.thenFixed fix_boardTail b
  have m := t.fst.pair (v.fst.pair (t.snd.pair y.snd.snd))
  have core := ((m.pair v.snd).pair y.snd.fst.snd.snd).paced Q
  have u := (y.fst.fst.fst.snd.fst.pair y.snd.fst).paced Q
  have r := Paid.input (F:=F) (a:=z) (T:=U)
  exact ((core.pair f).pair u).pair ((d.pair (r.snd.fst.fst.fst.pair y.snd.fst.fst)).paced Q)

/-! Two output forms of the second exchange. The next round rebuilds its own book before use, so no second book must cross the loop boundary. -/
section
open Packing

def clearIndex (F : Type) [Field F] : IndexStack F :=
  (0,fun _ _ => vacantSlot,zeroBook F)

theorem fixed_clear {X : Type} :
    Fixed F (fun _ : X => clearIndex F) := by
  have u := Fixed.num (F:=F) (X:=X) 0
  exact u.pair ((Bind.fix_single Bind.fix_ptr).empty.empty.pair
    ((u.pair (u.pair u).empty).seq fixed_junction).empty)

def reducedOut (a : Sheet F) :=
  ((reduced (resume a).1,clearIndex F),(grid a,rank a),(resume a).1.1)

structure Supported (a : Sheet F) : Prop where
  ready : Backed a
  runs : runsReady a.1
  valid : usable a
  sizes : consistent a

theorem supported (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks u K T) (e : Tight A w L J S K T) (s₀ : Rounds.Summed z) :
    Supported (sheet r p z v l u x) :=
  ⟨backed a₀ b₀ c e s₀,a₀.reader_ready s₀,usable_at a₀ b₀ c e,consistent_sheet⟩

theorem Supported.one (h : 0 < δ) (g : Supported Y₀) : 1 ≤ afterTime δ Y₀ :=
  (time_pos h g.ready.1).trans (after_room h g.ready.1).1

theorem paid_reducedOut (h : 0 < δ) (a : ι → Sheet F) (g : ∀ i, Supported (a i)) :
    Paced F a (fun i => reducedOut (a i)) (fun i => afterTime δ (a i))
      (fun i => readFactor (a i)) := by
  have r := fun i => (g i).ready
  have l := fun i => (g i).runs
  have q := fun i => (g i).valid
  have z := thinned_surface h a r l q
  have c := ((fixed_clear (F:=F)).paid a (fun i => (g i).one h)).paced (fun i => readFactor (a i))
  have m := (paid_sparse_grid h a r l q).pair
    (paid_rank_sparse h a r l q (fun i => (g i).sizes))
  exact (z.pair c).pair ((m.paced _).pair (paid_surface h a r l q).fst)

end

end NR53.Branched.Restart
