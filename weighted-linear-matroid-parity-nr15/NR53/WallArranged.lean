import NR53.WallTops
import NR53.WallBuds
import NR53.WallDepot

/-! Encode a group and offset by ordinary row-major indexing.
Width and ordinal for that slot are exact even if its list is empty. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a

section
variable {L : ShellGroup s Z t a → ℕ} {m : Menu (ShellGroup s Z t a) n}
    {code : ShellGroup s Z t a → ℕ} {z : Item F}
local notation "R₀" => readPorts s Z t a
local notation "A₀" => Ports.matrix (R₀) (gradedForm s Z t a (ds.map Step2.pivot))
local notation "st₀" => Ports.start (R₀)
local notation "tp₀" => tipBit s Z t a
variable {bank : Bank F} {src : Source}
local notation "md₀" => WallOutput.lists o (readCutoff s Z t a)
local notation "q₀" => kit w bank a n src
variable {stock : Depot F} {i₀ j₀ : ℕ} {slot : ShellGroup s Z t a}
local notation "mdL" => ceiling (md₀)
local notation "mdS" => staged (md₀)
local notation "key₀" => handle s Z t a
local notation "labels₀" => Index (mdL) (mdS)
local notation "data₀" => (w,stock,tops w stock)
local notation "base₀" => quota (data₀)

section

def bin (w : Atlas F) (j i : ℕ) := j*stride w + i
def rankId (w : Atlas F) (stock : Depot F) (code : (Γ) → ℕ) (p : Index L m) :=
  Concat.idAt (quota (w,stock,tops w stock)) (bin w (code p.1) (offset p)) p.2.2.val

omit [Field F] [DecidableEq F] in
theorem bin_eq (r : i₀ < stride w) (j : ℕ) :
    bin w j i₀ / stride w = j ∧ bin w j i₀ % stride w = i₀ := by
  have b : 0 < stride w := by unfold stride;omega
  simp [bin,mul_comm j,Nat.mul_add_div,b,Nat.div_eq_of_lt r,Nat.mod_eq_of_lt r]

omit [Field F] [DecidableEq F] in
theorem bin_less (r : i₀ < stride w) (l : j₀ < k) : bin w j₀ i₀ < k*stride w := by
  have u := Nat.mul_le_mul_right (stride w) l
  rw [Nat.succ_mul] at u
  unfold bin
  omega

omit [Field F] [DecidableEq F] in
theorem step_up (r : i₀ < stride w) (l : j₀ < k) (q : ℕ) :
    bin w j₀ i₀ < bin w k q :=
  (bin_less r l).trans_le (Nat.le_add_right _ _)

omit [Field F] [DecidableEq F] in
theorem quota_eq (r : i₀ < stride w) (j : ℕ) :
    (base₀) (bin w j i₀) = sizeAt (data₀) j i₀ := by
  simp only [quota,(bin_eq r j).1,(bin_eq r j).2]

theorem offset_small (h : HI.Capture.Ready s Z t a ds w) (p : (labels₀)) :
    offset p < stride w := by
  rw [stride,h.grading.chart.height]
  exact p.2.1.isLt.trans_le (height_limit o _)

theorem Matches.size (v : Matches o w stock) (h : HI.Capture.Ready s Z t a ds w)
    (p : (labels₀)) :
    (base₀) (bin w ((key₀) p.1) (offset p)) =
      (entries ((mdS) p.1 (offset p+1))).length := by
  rw [quota_eq (offset_small h p),sizeAt]
  simp only [v.height h.grading.chart.height p.1 (handle_bound h p.1),
    ite_eq_left (show offset p < (mdL) p.1 from p.2.1.isLt),entries_length,
    (v.list _ _ (Nat.succ_pos _) (offset_small h p)).1]

theorem Matches.fits (v : Matches o w stock) (h : HI.Capture.Ready s Z t a ds w)
    (p : (labels₀)) :
    rankId w stock (key₀) p < Concat.width (base₀) (bins w) :=
  Concat.before (bin_less (offset_small h p) (handle_bound h _))
    (by rw [v.size h p];exact p.2.2.isLt)

end

/-! Trailing stages are discarded while interior missing stages have an
actual zero vector and an empty membership mask. Both orientations share it. -/
section
variable {h₀ : UMP.Augment.Completed A s Z}

omit [DecidableEq F] in
theorem reply_ok {l : List (UMP.Selection n)} {v : UMP.Selection n → (Λ) → F}
    {p : Sheet F} (q : OnList s Z t a p l v) (z : v ∅ = 0) (i : Fin (entries l).length) :
    Relays s Z t a (reply p i.val) ((entries l).get i) (v ((entries l).get i)) := by
  cases l with
  | nil =>
    have b : p.1 = 0 := q.1
    have e : (entries ([] : List (UMP.Selection n))).get i = ∅ := by
      exact (((entries_mem _ _).mp (List.get_mem _ i)).resolve_left (by simp)).2
    rw [reply,ite_eq_left b,e,z]
    exact ⟨by simp [silent],codes_zero _⟩
  | cons g gs =>
    have b : p.1 ≠ 0 := by rw [q.1];simp
    rw [reply,ite_eq_right b]
    exact q.2 i.val i.isLt

theorem Matches.actual (u : Matches o w stock) (h : HI.Capture.Ready s Z t a ds w)
    (c : Contacts h₀ t a ps) (p : (labels₀)) :
    Actual (key₀) o p ((arrange w stock).2 (rankId w stock (key₀) p)) := by
  have e := u.list p.1 (offset p+1) (Nat.succ_pos _) (offset_small h p)
  have ans := reply_ok e (by simp [safe]) p.2.2
  have r := offset_small h p
  have le := bin_less r (handle_bound h p.1)
  have b : p.2.2.val < (base₀) (bin w ((key₀) p.1) (offset p)) := by
    rw [u.size h p];exact p.2.2.isLt
  have eq := Concat.entry (emptyItem F) (emitItem (data₀)) le b
  have eq' : (arrange w stock).2 (rankId w stock (key₀) p) =
      entryAt w ((key₀) p.1) (offset p) (reply (stock ((key₀) p.1) (offset p+1)) p.2.2.val) := by
    apply eq.trans
    simp only [emitItem,(bin_eq r _).1,(bin_eq r _).2]
  rw [eq']
  obtain ⟨a₁,a₂,g⟩ := handle_info c h p.1
  exact ⟨⟨⟨rfl,rfl,rfl,ans.1⟩,a₁,a₂⟩,g,ans.2⟩

end

/-! A flat position represents exactly a group, an offset and a local
ordinal. Earlier groups and earlier offsets always precede later ones. -/
section
variable (v₀ : Matches o w stock) (h : HI.Capture.Ready s Z t a ds w)

include v₀ h

theorem Matches.onto (l : i₀ < Concat.width (base₀) (bins w)) :
    ∃ p : (labels₀), rankId w stock (key₀) p = i₀ := by
  obtain ⟨u,b,k,m,eq⟩ := Concat.onto l
  have r : 0 < stride w := Nat.succ_pos _
  have cap : u/stride w < w.1.1.2 := (Nat.div_lt_iff_lt_mul r).mpr b
  have lt : u%stride w < tops w stock (u/stride w) := by
    by_contra e
    simp [quota,sizeAt,e] at m
  obtain ⟨i,hi⟩ := v₀.found cap (Nat.zero_le _ |>.trans_lt lt)
  have e : bin w ((key₀) i) (u%stride w) = u := by
    rw [bin,hi,mul_comm, Nat.div_add_mod]
  let j : Fin ((mdL) i) := ⟨u%stride w,by
    rw [← v₀.height h.grading.chart.height i (handle_bound h i),hi]
    exact lt⟩
  have g : k < (entries ((mdS) i (j.val+1))).length := by
    rw [entries_length,← (v₀.list _ _ (Nat.succ_pos _) (Nat.mod_lt u r)).1,hi]
    simpa only [quota,sizeAt,ite_eq_left lt] using m
  let p : (labels₀) := ⟨i,j,⟨k,g⟩⟩
  refine ⟨p,?_⟩
  change Concat.idAt (base₀) (bin w ((key₀) i) (u%stride w)) k = _
  rw [e];exact eq

theorem Matches.less (p q : (labels₀))
    (l : (key₀) p.1 < (key₀) q.1 ∨ p.1 = q.1 ∧
      (offset p < offset q ∨ offset p = offset q ∧ p.2.2.val < q.2.2.val)) :
    rankId w stock (key₀) p < rankId w stock (key₀) q := by
  have b : p.2.2.val < (base₀) (bin w ((key₀) p.1) (offset p)) := by
    rw [v₀.size h p]
    exact p.2.2.isLt
  unfold rankId
  rcases l with l|⟨e,l|⟨f,l⟩⟩
  · exact (Concat.before (step_up (offset_small h p) l (offset q)) b).trans_le
      (Nat.le_add_right _ _)
  · have lt : bin w ((key₀) p.1) (offset p) < bin w ((key₀) q.1) (offset q) := by
      rw [e];exact Nat.add_lt_add_left l _
    exact (Concat.before lt b).trans_le (Nat.le_add_right _ _)
  · rw [congrArg (key₀) e,f]
    exact Nat.add_lt_add_left l _

end

end

/-! The slot count is computed by a maximum scan per physical address.
After that scan the slot size and each record are scalar reads. -/
section
variable {g : X → Atlas F} {q₁ : X → Piles F} {l j k₁ : X → ℕ}

theorem fixed_stride (h : Fixed F g) : Fixed F (fun x => stride (g x)) :=
  ((Fixed.num 2).times h.fst.fst.fst).inc (.num 1)

theorem fixed_bins (h : Fixed F g) : Fixed F (fun x => bins (g x)) :=
  h.fst.fst.snd.times (fixed_stride h)

theorem fixed_silent : Fixed F (fun _ : X => silent F) :=
  (Fixed.bit false).empty.pair (fixed_basePoint ((Fixed.bit false).pair (.num 0)) (.lit 0))

theorem fixed_emptyItem : Fixed F (fun _ : X => emptyItem F) :=
  ((Fixed.num 0).pair (.num 0)).pair
    (fixed_zeroTag.pair (fixed_silent.snd.pair fixed_silent.snd))

theorem fixed_quota (h : Fixed F q₁) (v : Fixed F l) :
    Fixed F (fun x => quota (q₁ x) (l x)) := by
  have i := v.rem (fixed_stride h.fst)
  have y := v.quot (fixed_stride h.fst)
  have n := ((h.snd.fst.get y).get (i.inc (.num 1))).fst
  exact (i.lt (h.snd.snd.get y)).by_test (fixed_max (.num 1) n) (.num 0)

theorem fixed_entryAt {u₁ : X → Reply F}
    (h : Fixed F g) (t : Fixed F j) (v : Fixed F l) (r₁ : Fixed F u₁) :
    Fixed F (fun x => entryAt (g x) (j x) (l x) (u₁ x)) := by
  have y := fixed_tagAt h t
  have head := ((fixed_stride h).dec (h.snd.snd.get y.snd).clip).pair
    ((Fixed.num 1).dec y.fst.ofBool)
  have tail := ((Fixed.bit true).pair (t.pair (v.pair r₁.fst))).pair
    ((fixed_basePoint y (.lit 1)).pair r₁.snd)
  exact head.pair tail

theorem fixed_emitItem (h : Fixed F q₁) (v : Fixed F l) (k : Fixed F k₁) :
    Fixed F (fun x => emitItem (q₁ x) (l x) (k₁ x)) := by
  have i := v.rem (fixed_stride h.fst)
  have y := v.quot (fixed_stride h.fst)
  have u := (h.snd.fst.get y).get (i.inc (.num 1))
  exact fixed_entryAt h.fst y i
    ((u.fst.eq (.num 0)).by_test fixed_silent (u.snd.get k))

theorem paid_tops (w : ι → Atlas F) (x : ι → Depot F) (h : Budget U)
    (cap : ∀ i, ((w i).1.1.2:ℝ) * (((stride (w i)+1:ℕ):ℝ)+1) ≤ U i) :
    Paid F (fun i => (w i,x i)) (fun i => tops (w i) (x i)) U := by
  have a := Fixed.var (F := F) (X := Atlas F × Depot F)
  have b := Fixed.var (F := F) (X := ((Atlas F × Depot F) × ℕ) × ℕ)
  have y := (b.snd.eq (.num 0)).either
    ((Fixed.num 0).lt (((b.fst.fst.snd.get b.fst.snd).get b.snd).fst))
  exact Fixed.tableMax a.fst.fst.fst.snd ((fixed_stride a.fst).inc (.num 1))
    y b.snd.asInt _ h cap

end

/-! All candidate lists are compacted by a single loop over the slots.
The cost includes the last-stage scan and the writes of dummy items. -/
section

def volume (w : Atlas F) (v : Depot F) :=
  Concat.width (quota (w,v,tops w v)) (bins w)

omit [DecidableEq F] in
theorem arrange_size (w : Atlas F) (v : Depot F) :
    (arrange w v).1.1 = volume w v := by
  exact Concat.number (emptyItem F) (quota (w,v,tops w v)) (emitItem (w,v,tops w v)) (bins w)

theorem paid_flatten (q : ι → Piles F) (h : Budget U) (c : ℕ)
    (cap : ∀ i, (bins (q i).1:ℝ) +
      (Concat.width (quota (q i)) (bins (q i).1):ℝ) ≤ c * U i) :
    Paid F q (fun i => flatten (q i)) U := by
  have x := Fixed.var (F := F) (X := Piles F)
  have y := Fixed.var (F := F) (X := Piles F × ℕ)
  have z := Fixed.var (F := F) (X := (Piles F × ℕ) × ℕ)
  have out := Concat.paid (fixed_bins x.fst) (fixed_quota y.fst y.snd)
    fixed_emptyItem (fixed_emitItem z.fst.fst z.fst.snd z.snd) q h c cap
  exact (out.fst.pair ((Fixed.bit true).empty.paid _ h)).pair out.snd

theorem paid_arrange (w : ι → Atlas F) (v : ι → Depot F) (h : Budget U) (c : ℕ)
    (cap : ∀ i, (bins (w i):ℝ) + volume (w i) (v i) ≤ c * U i) :
    Paid F (fun i => (w i,v i)) (fun i => arrange (w i) (v i)) U := by
  let L := fun i => ((w i).1.1.2:ℝ)*(((stride (w i)+1:ℕ):ℝ)+1) + 1
  have b : Budget L := fun i => by unfold L;simp;positivity
  have a := paid_tops w v b (fun i => le_add_of_nonneg_right zero_le_one)
  have e := a.grow (U := U) (3*c+1) (by
    intro i
    have s := cap i
    have j := h i
    unfold bins stride at s
    unfold L stride
    push_cast at s ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (volume (w i) (v i)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (w i).1.1.2) (Nat.cast_nonneg (α := ℝ) (w i).1.1.1)])
  have y := Paid.input (F := F) (a := fun i => (w i,v i)) (T := U)
  exact (y.fst.pair (y.snd.pair e)).seq (paid_flatten _ h c cap)

end

/-! At most five records per input pair on average. This counts all
interior dummy records, including those on the inactive parity. -/
section
variable {L : ShellGroup s Z t a → ℕ} {m : Menu (ShellGroup s Z t a) n}
    {code : ShellGroup s Z t a → ℕ} {z : Item F}
local notation "R₀" => readPorts s Z t a
local notation "A₀" => Ports.matrix (R₀) (gradedForm s Z t a (ds.map Step2.pivot))
local notation "st₀" => Ports.start (R₀)
local notation "tp₀" => tipBit s Z t a
variable {bank : Bank F} {src : Source}
local notation "md₀" => WallOutput.lists o (readCutoff s Z t a)
local notation "q₀" => kit w bank a n src
variable {stock : Depot F} {i₀ j₀ : ℕ} {slot : ShellGroup s Z t a}
local notation "mdL" => ceiling (md₀)
local notation "mdS" => staged (md₀)
local notation "key₀" => handle s Z t a
local notation "labels₀" => Index (mdL) (mdS)
local notation "data₀" => (w,stock,tops w stock)
local notation "base₀" => quota (data₀)

section

theorem Matches.card (v : Matches o w stock) (h : HI.Capture.Ready s Z t a ds w) :
    volume w stock ≤ Fintype.card (labels₀) := by
  let e : (labels₀) → Fin (volume w stock) :=
    fun p => ⟨rankId w stock (key₀) p,v.fits h p⟩
  have sur : Function.Surjective e := by
    intro i
    obtain ⟨p,b⟩ := v.onto h i.isLt
    exact ⟨p,Fin.ext b⟩
  exact (Fintype.card_fin _).symm.le.trans (Fintype.card_le_of_surjective _ sur)

open UMP.HI.Face.Stair.Layout in
omit [DecidableEq F] in
theorem capacity {I W : Type} [Fintype I] [DecidableEq I]
    {L tip : I → ℕ} {m : Menu I n} {x : I → UMP.Selection n → W → F} {g : Fin n → I}
    (P : ∀ i, Side (x i) (m i) (UMP.HI.Face.Stair.part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (UMP.HI.Face.Stair.part g (univ \ s) i) (L i) (1 - tip i)) :
    Fintype.card (Index L m) ≤ 5*n := by
  let Y := Layout.Paid L m tip ⊕ Layout.Paid L m (fun i => 1-tip i)
  let e : Y → Index L m := Sum.elim Subtype.val Subtype.val
  have sur : Function.Surjective e := by
    intro p
    by_cases h : Layout.paid tip p
    · exact ⟨.inl ⟨p,h⟩,rfl⟩
    · have t := (P p.1).bt
      have b : Layout.paid (fun i => 1-tip i) p := by
        unfold Layout.paid at *
        dsimp only;omega
      exact ⟨.inr ⟨p,b⟩,rfl⟩
  have h := Fintype.card_le_of_surjective _ sur
  have l := (paid_bound P).2
  have z := (paid_bound Q).2
  rw [card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin] at z
  dsimp only [Y] at h
  rw [Fintype.card_sum] at h
  have m : s.card ≤ n := by simpa using card_le_univ s
  omega

end

/-! The compact array has the same tests as the wall output at the
logged hit. The storage bound is independent of the number of layers. -/
section

theorem numeric_sort {I : Type} [LinearOrder I]
    {L : I → ℕ} {m : Menu I n} {code : I → ℕ} {num : Indexer L m}
    (s : ∀ i j, i < j → code i < code j)
    (h : ∀ p q : Index L m, (code p.1 < code q.1 ∨ p.1 = q.1 ∧
      (offset p < offset q ∨ offset p = offset q ∧ p.2.2.val < q.2.2.val)) →
        num p < num q) : along num := by
  intro p q l
  apply h
  exact (Prod.Lex.toLex_lt_toLex.mp l).imp (s _ _) (fun u =>
    ⟨u.1,Prod.Lex.toLex_lt_toLex.mp u.2⟩)

variable (v₀ : Matches o w stock) (h : HI.Capture.Ready s Z t a ds w)
include v₀ h

theorem Matches.banked : Banked o (arrange w stock) := by
  obtain ⟨A,h₀,T,k,x,y,good,hit⟩ := h.grading.trace
  have c := scheduleLog_contacts h₀ good h.grading.cap hit
  have inj := handle_unique c
  let order := LinearOrder.lift' (key₀) inj
  refine ⟨order,rankId w stock (key₀),(key₀),inj,?_,?_,fun p => v₀.actual h c p⟩
  · exact numeric_sort (code := (key₀)) (fun _ _ u => u) (v₀.less h)
  · intro j
    rw [arrange_size]
    refine ⟨fun a => v₀.onto h a.1,?_⟩
    rintro ⟨p,rfl⟩
    exact ⟨v₀.fits h p,rfl⟩

set_option maxHeartbeats 700000 in
theorem Matches.bound (l : o.Local (ds.map Step2.pivot)) :
    volume w stock ≤ 5*n := by
  obtain ⟨A,h₀,T,k,x,y,good,hit⟩ := h.grading.trace
  have c := scheduleLog_contacts h₀ good h.grading.cap hit
  have levels := schedule_levels h₀ good h.grading.cap (scheduleLog_hit hit).1
  have built := l.bases c levels
  apply (v₀.card h).trans
  rw [readCutoff_eq c]
  let m₁ := o.lists (cutoff c)
  let sites := bud_sites_general h₀ good h.grading.cap hit m₁
  exact capacity (s := s) (g := groupOf s Z t a) (x := groupColumn s Z t a
    (ds.map Step2.pivot)) (tip := tp₀)
    (fun i => Classical.choice (c.paid_side levels built sites i true))
    (fun i => Classical.choice (c.paid_side levels built sites i false))

end

end

end NR53.Ladder.Wall
