import NR53.TieLabObserveRanges
import NR53.PageSpotCost
import NR53.PageSerialBare

/-! Keep the actual guide and cut points computed by the sparse postorder algorithm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Observed
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Phys.Reader.Collect Roll
open Branched
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ}
  {labels : Mem ℕ} {fees : Mem ℤ} {c : Mem F} {l : ℕ} {grid : Grid F}
  {ans : Cabinet F × Grid F} {base : Mem ℕ} {y : Roll.Layer F}
  {κ' : Replace.Packet F} {M₀ : Mem (Pile F)} {β' : Spin.Structure (Fin n)}
open Postorder.Split.Pages Postorder.Split.Pages.Compressed Collect.Splitter
variable {Y : Type} {q : Fin n → Y} {ι : Type*} {δ : ℝ} {time : ι → ℝ}
  {n₀ a₀ b₀ : ι → ℕ} {Z : ι → Cabinet F} {Z₀ : ι → Reduce.Peel.State F}
  {zp : Reduce.Peel.State F} {Y₀ : ι → Roll.Layer F}
open Wedge.Spin.Fold
variable {xs : List (Slip F (Fin n))} {b : Slip F (Fin n)}
  {y₀ : Refill.File F} {z₀ : Cabinet F}
open Postorder.Split Contacts.Remap Branched.Refill
variable {cuts : Postorder.Split.Table} {i j k o : ℕ} {pos : Mem ℕ}
  {sites : ι → Postorder.Split.Table} {p₀ : ι → Mem ℕ} {packets : ι → Replace.Packet F}
  {vs : Fast.Ranges}

def guideAt (n a : ℕ) (w : Reduce.Peel.State F) :=
  let x := request n a w
  ((Postorder.Split.Pages.update x.1 x.2).1,spots x)

def indexAt (n a : ℕ) (z : Cabinet F) := guideAt n a (stack n z)

theorem paid_guide (s : ∀ i, Allowed (n₀ i) (a₀ i) (Z i) (Z₀ i))
    (h : 0 < δ) (b : Budget time) (m : ∀ i, (n₀ i:ℝ) ≤ time i)
    (r : ∀ i, price δ (n₀ i) (a₀ i) (Z i) (Z₀ i) ≤ time i) :
    Paid F (fun i => ((n₀ i,a₀ i,Reduce.Peel.projected (Z₀ i)),(Uncut.thin (Z i)).2))
      (fun i => guideAt (n₀ i) (a₀ i) (Z₀ i)) time := by
  let w := fun i => request (n₀ i) (a₀ i) (Z₀ i)
  have c := paid_from_piles h w (fun _ => []) (fun i => (s i).valid)
    (fun i => (Uncut.thin (Z i)).2) (fun i => Roll.depth (Roll.layer (Z i)))
    (fun i => (s i).uses) (fun i => (s i).bound)
  have z := guide_from_piles h w (fun _ => []) (fun i => (s i).valid)
    (fun i => (Uncut.thin (Z i)).2) (fun i => Roll.depth (Roll.layer (Z i)))
    (fun i => (s i).uses) (fun i => (s i).bound)
  have y := Paid.input (F:=F)
    (a:=fun i => ((n₀ i,a₀ i,Reduce.Peel.projected (Z₀ i)),(Uncut.thin (Z i)).2)) (T:=time)
  have v := ((y.fst.seq (paid_bare n₀ a₀ Z₀ b m)).pair y.snd)
  exact (v.seq (c.mono r)).snd.pair (v.seq (z.mono r))

theorem pay_index (h : 0 < δ) (u : ∀ i, Source (n₀ i) (a₀ i) (Z i))
    (s : ∀ i, Allowed (n₀ i) (a₀ i) (Z i) (stack (n₀ i) (Z i))) :
    Paid F (fun i => Uncut.thin (Z i)) (fun i => indexAt (n₀ i) (a₀ i) (Z i))
      (fun i => bill δ (n₀ i) (a₀ i) (Z i)) := by
  let T := fun i => bill δ (n₀ i) (a₀ i) (Z i)
  let w := fun i => stack (n₀ i) (Z i)
  have r (i) : 1 ≤ price δ (n₀ i) (a₀ i) (Z i) (w i) := price_min ..
  have d (i) : readerFee (Roll.layer (Z i)) ≤ T i :=
    le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
        (le_add_of_nonneg_right (zero_le_one.trans (r i))))
  have v (i) : 0 ≤ readerFee (Roll.layer (Z i)) := Nat.cast_nonneg _
  have n (i) : (n₀ i:ℝ) ≤ T i := le_trans (le_add_of_nonneg_left (v i))
    (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (le_add_of_nonneg_right (zero_le_one.trans (r i))))
  have m (i) : ((Reduce.pack (n₀ i) (record (Uncut.thin (Z i)))).1:ℝ) ≤ T i :=
    le_trans (le_add_of_nonneg_left (add_nonneg (v i) (Nat.cast_nonneg _)))
      (le_add_of_nonneg_right (zero_le_one.trans (r i)))
  have c (i) : price δ (n₀ i) (a₀ i) (Z i) (w i) ≤ T i :=
    le_add_of_nonneg_left (add_nonneg (add_nonneg (v i) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have b : Budget T := fun i => (r i).trans (c i)
  have p := Paid.input (F:=F) (a:=fun i => Uncut.thin (Z i)) (T:=T)
  have k := p.fst.fst.fst.fst.fst.congr (fun i => (u i).size)
  exact ((k.fst.pair (k.snd.pair (paid_trim u b d n m))).pair p.snd).seq
    (paid_guide s h b n c)

theorem paid_index (s : ∀ i, Full (n₀ i) (a₀ i) (Z i)) :
    Paid F (fun i => Uncut.thin (Z i)) (fun i => indexAt (n₀ i) (a₀ i) (Z i))
      (fun i => rate (n₀ i) (a₀ i)) := by
  have d : (0:ℝ) < 1/2 := by norm_num
  exact (pay_index d (fun i => (s i).start) (fun i => (s i).ready)).grow 36000 fun i =>
    by rw [Nat.cast_ofNat];exact (s i).shape.total (s i).start (s i).rows (s i).length d le_rfl

/-! The postorder solver's cuts and guide satisfy both hypotheses of the local coverage lemma. -/
def directory (n a : ℕ) (z : Cabinet F) :=
  let b := indexAt n a z
  ranges n (result n z).1 b.1 b.2

theorem Full.count (h : Full n a z) :
    (directory n a z).1.1 ≤ 4*a+2 := by
  have b := h.ready.valid.result.2
  change (directory n a z).1.1 ≤ 4*(Bands.rowSet n (Retie.lit n a)).card+2+0 at b
  rw [row_count h.rows,add_zero] at b
  exact b

theorem Full.map (h : Full n a z)
    (book : Footprint r (result n z).1 β root π p σ J C M)
    (labels : Mem ℕ) (fees : Mem ℤ) :
    Fast.Good (emptyPage n a labels fees (result n z).1) (directory n a z) :=
  correct_ranges book (Runs.from_update h.ready.valid) (correct_spots h.ready.valid)
    rfl labels fees a

theorem tape_le (h : κ.1 ≤ 10*n) (u : cuts.1 ≤ 4*a+2) :
    Runs.Short.tapeTime (layout n κ) cuts ≤ 100*rate n a := by
  have t := (logFactor_mono h).trans (top_le n)
  change ((cuts.1:ℝ)+1)*(((n:ℝ)+1)*logFactor κ.1)+
    ((cuts.1:ℝ)+1)*((n:ℝ)+κ.1+1) ≤ _
  refine le_trans (b:=((↑(4*a+2:ℕ):ℝ)+1)*(((n:ℝ)+1)*↑(8*logFactor n:ℕ))+
    ((↑(4*a+2:ℕ):ℝ)+1)*((n:ℝ)+↑(10*n:ℕ)+1)) (by gcongr) ?_
  unfold rate
  push_cast
  rw [← sub_nonneg];ring_nf;positivity

theorem rate_room (n a : ℕ) : (n:ℝ)+1 ≤ rate n a := by
  unfold rate
  rw [← sub_nonneg];ring_nf;positivity

theorem rate_pos (n a : ℕ) : 1 ≤ rate n a := by
  exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (rate_room _ _)

/-! Compute the entry arrays, paying for all binary searches and individual address lookups. -/
theorem paid_layout (b : Budget time) (m : ∀ i, (n₀ i:ℝ) ≤ time i) (g : ι → Replace.Packet F) :
    Paid F (fun i => (n₀ i,g i)) (fun i => layout (n₀ i) (g i)) time := by
  let t := fun i => (n₀ i,g i)
  have a := Fixed.var (F:=F) (X:=ℕ × Replace.Packet F)
  have d := Fixed.var (F:=F) (X:=(ℕ × Replace.Packet F) × ℕ)
  have r : Paid F t (fun i => tab 0 (n₀ i) id) time :=
    a.fst.payTab (.num 0) d.snd t b m
  have x := ((a.fst.pair ((Fixed.bit false).empty.pair (Fixed.lit 0).empty.empty)).pair
    (Fixed.int 0).empty).pair a.snd
  exact (((a.fst.pair (.num 0)).paid t b).pair (r.pair r)).pair (x.paid t b)

theorem paid_dir (s : ∀ i, Full (n₀ i) (a₀ i) (Z i)) :
    Paid F (fun i => Uncut.thin (Z i)) (fun i => directory (n₀ i) (a₀ i) (Z i))
      (fun i => rate (n₀ i) (a₀ i)) := by
  let T := fun i => rate (n₀ i) (a₀ i)
  let t := fun i => (result (n₀ i) (Z i)).1
  have b : Budget T := fun _ => rate_pos _ _
  have m (i) : (n₀ i:ℝ) ≤ T i :=
    (le_add_of_nonneg_right zero_le_one).trans (rate_room _ _)
  have p := Paid.input (F:=F) (a:=fun i => Uncut.thin (Z i)) (T:=T)
  have u := p.fst.fst.fst.fst.fst.fst.congr (fun i => (s i).start.count)
  have y := (u.pair (paid s).fst).seq (paid_layout b m t)
  exact (y.pair (paid_index s)).seq ((Fast.paid_spans _).grow 100 fun i => by
    rw [Nat.cast_ofNat];exact tape_le (s i).length (s i).count)

/-! The postorder priority ordering is retained even when intervals change their pivot. Compute it at the same price as the guide. -/
theorem keys_eq (n : ℕ) (w : Reduce.Peel.State F) :
    Retie.keys n (next n w).1 =
    (Heavy.run (Retie.job n w.1 w.2.2).rankInput).2.1 := by
  have h : Retie.rankInput n (next n w).1 = (Retie.job n w.1 w.2.2).rankInput :=
    Prod.ext rfl (Restitch.masks_next _)
  rw [Retie.keys,h]

theorem paid_rank (s : ∀ i, Allowed (n₀ i) (a₀ i) (Z i) (Z₀ i))
    (h : 0 < δ) (b : Budget time) (m : ∀ i, (n₀ i:ℝ) ≤ time i)
    (r : ∀ i, price δ (n₀ i) (a₀ i) (Z i) (Z₀ i) ≤ time i) :
    Paid F (fun i => ((n₀ i,a₀ i,Reduce.Peel.projected (Z₀ i)),(Uncut.thin (Z i)).2))
      (fun i => Retie.keys (n₀ i) (next (n₀ i) (Z₀ i)).1) time := by
  let w := fun i => request (n₀ i) (a₀ i) (Z₀ i)
  have c := paid_order h w (fun _ => []) (fun i => (s i).valid)
    (fun i => Roll.depth (Roll.layer (Z i)))
  have y := Paid.input (F:=F)
    (a:=fun i => ((n₀ i,a₀ i,Reduce.Peel.projected (Z₀ i)),(Uncut.thin (Z i)).2)) (T:=time)
  exact ((y.fst.seq (paid_bare n₀ a₀ Z₀ b m)).seq (c.mono r)).congr
    fun i => (keys_eq (n₀ i) (Z₀ i)).symm

theorem pay_keys (h : 0 < δ) (u : ∀ i, Source (n₀ i) (a₀ i) (Z i))
    (s : ∀ i, Allowed (n₀ i) (a₀ i) (Z i) (stack (n₀ i) (Z i))) :
    Paid F (fun i => Uncut.thin (Z i)) (fun i => Retie.keys (n₀ i) (result (n₀ i) (Z i)).1)
      (fun i => bill δ (n₀ i) (a₀ i) (Z i)) := by
  let T := fun i => bill δ (n₀ i) (a₀ i) (Z i)
  let w := fun i => stack (n₀ i) (Z i)
  have r (i) : 1 ≤ price δ (n₀ i) (a₀ i) (Z i) (w i) := price_min ..
  have d (i) : readerFee (Roll.layer (Z i)) ≤ T i :=
    le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
        (le_add_of_nonneg_right (zero_le_one.trans (r i))))
  have v (i) : 0 ≤ readerFee (Roll.layer (Z i)) := Nat.cast_nonneg _
  have n (i) : (n₀ i:ℝ) ≤ T i := le_trans (le_add_of_nonneg_left (v i))
    (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (le_add_of_nonneg_right (zero_le_one.trans (r i))))
  have m (i) : ((Reduce.pack (n₀ i) (record (Uncut.thin (Z i)))).1:ℝ) ≤ T i :=
    le_trans (le_add_of_nonneg_left (add_nonneg (v i) (Nat.cast_nonneg _)))
      (le_add_of_nonneg_right (zero_le_one.trans (r i)))
  have c (i) : price δ (n₀ i) (a₀ i) (Z i) (w i) ≤ T i :=
    le_add_of_nonneg_left (add_nonneg (add_nonneg (v i) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have b : Budget T := fun i => (r i).trans (c i)
  have p := Paid.input (F:=F) (a:=fun i => Uncut.thin (Z i)) (T:=T)
  have k := p.fst.fst.fst.fst.fst.congr (fun i => (u i).size)
  exact ((k.fst.pair (k.snd.pair (paid_trim u b d n m))).pair p.snd).seq
    (paid_rank s h b n c)

theorem paid_keys (s : ∀ i, Full (n₀ i) (a₀ i) (Z i)) :
    Paid F (fun i => Uncut.thin (Z i)) (fun i => Retie.keys (n₀ i) (result (n₀ i) (Z i)).1)
      (fun i => rate (n₀ i) (a₀ i)) := by
  have d : (0:ℝ) < 1/2 := by norm_num
  exact (pay_keys d (fun i => (s i).start) (fun i => (s i).ready)).grow 36000 fun i =>
    by rw [Nat.cast_ofNat];exact (s i).shape.total (s i).start (s i).rows (s i).length d le_rfl

/-! A normalized packet, its block directory and the maintained axis order. The empty contact slot is a reference value throughout. -/
section
variable {labels₀ : ι → Mem ℕ} {fees₀ : ι → Mem ℤ} {vs₀ : ι → Fast.Ranges}
  {c₀ : ι → Mem F} {α₀ : ι → ℤ} {args : ι → Fast.Input F} {dim : ι → ℕ}
  {J₀ : Type} {h : ι → J₀}

abbrev Mounted (F : Type) := Fast.Input F × Mem ℕ

def mount (n a : ℕ) (κ : Replace.Packet F) (labels : Mem ℕ) (π : Fin n → ℤ)
    (vs : Fast.Ranges) : Mounted F :=
  ((emptyPage n a labels (padAxes π 0) κ,vs),Retie.keys n κ)

structure Indexed (n a : ℕ) (κ : Replace.Packet F) (vs : Fast.Ranges) : Prop where
  length : κ.1 ≤ 10*n
  count : vs.1.1 ≤ 4*a+2
  good : ∀ labels fees, Fast.Good (emptyPage n a labels fees κ) vs

theorem Full.indexed (s : Full n a z)
    (book : Footprint r (result n z).1 β root π p σ J C M) :
    Indexed n a (result n z).1 (directory n a z) :=
  ⟨s.length,s.count,s.map book⟩

def post (n a : ℕ) (labels : Mem ℕ) (z : Cabinet F) :=
  let w := result n z
  (mount n a w.1 labels (Gauge.rawFee n w.2.2) (directory n a z),w.2.1)

theorem pad_tab {E : Type} (n : ℕ) (f : Mem E) (d : E) :
    tab d n f = padAxes (fun i : Fin n => f i.val) d := by
  funext i
  by_cases l : i < n
  · simp [tab,padAxes,l]
  simp [tab,padAxes,l]

theorem pay_copy (n : ι → ℕ) (fees : ι → Mem ℤ) (b : Budget time)
    (t : ∀ i, (n i:ℝ) ≤ time i) :
    Paid F (fun i => (n i,fees i)) (fun i => padAxes (Gauge.rawFee (n i) (fees i)) 0) time := by
  have v := Fixed.var (F:=F) (X:=(ℕ × Mem ℤ) × ℕ)
  have y := Fixed.var (F:=F) (X:=ℕ × Mem ℤ)
  exact (y.fst.payTab (.int 0) (v.fst.snd.get v.snd) _ b t).congr
    (fun i => pad_tab (n i) (fees i) 0)

theorem pay_page (y₁ : Paid F h n₀ time) (y₂ : Paid F h a₀ time)
    (y₃ : Paid F h labels₀ time) (y₄ : Paid F h fees₀ time) (y₅ : Paid F h packets time)
    (b : Budget time) :
    Paid F h (fun i => emptyPage (n₀ i) (a₀ i) (labels₀ i) (fees₀ i) (packets i)) time := by
  have x := (Fixed.bit (F:=F) false).empty.paid h b
  have e := (Fixed.lit (F:=F) 0).empty.empty.paid h b
  exact ((y₂.pair (((y₁.pair (x.pair e)).pair y₄).pair y₅)).pair
    ((Fixed.lit 0).empty.empty.empty.paid h b)).pair y₃

end

end NR53.Repair.Actual.Observed
