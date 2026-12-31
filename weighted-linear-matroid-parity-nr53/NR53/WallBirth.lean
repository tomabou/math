import NR53.WallOutside
import NR53.WallLocal
import UMP.HIWallSchedule

/-! Expose the last table at an external bud. An input pair that has
never entered a positive cut is represented by a single ordinary record. -/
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

section
variable {h₀ : UMP.Augment.Completed A s Z}

def hidden (w : Atlas F) := tab false w.1.1.2 (inside w)
def solo (w : Atlas F) (j : ℕ) : Sheet F :=
  (1, fun _ => (store (fun _ => false) (j/2) true, basePoint (tagAt w (j+1)) 1))
def rootAt (w : Atlas F) (v : Depot F) (m : Mem Bool) (j k : ℕ) : Sheet F :=
  if m j then idle F
  else if j < realEnd w.1 then (if j%2 = 0 ∧ k = 1 then solo w j else idle F)
  else if k ≤ (w.2.2 j).toNat then v j k else idle F

def expose (w : Atlas F) (v : Depot F) :=
  NR53.grid (idle F) w.1.1.2 (stride w + 1) (rootAt w v (hidden w))

def original (o : WallOutput s Z t a) (i : ↥(maxima s Z t a)) (k : ℕ) :=
  if k ≤ (localSupport univ i.val).card then (o i k).ids else []

structure RecordsAt (o : WallOutput s Z t a) (v : Depot F) : Prop where
  stored : ∀ i k, 0 < k → k ≤ 2*a+1 →
    OnList s Z t a (v (handle s Z t a (.inl i)) k) (original o i k)
      (safe o.vector (.inl i))
  origins : ∀ j k, 0 < k → k ≤ 2*a+1 → 0 < (v j k).1 →
    ∃ q ∈ keptPairs s Z t a, HI.ident q.2 = j

omit [DecidableEq F] in
theorem exposed (g : j₀ < w.1.1.2) (l : k ≤ stride w) :
    expose w stock j₀ k = rootAt w stock (inside w) j₀ k := by
  rw [expose,NR53.grid,tab_in _ _ g,tab_in _ _ (Nat.lt_succ_of_le l)]
  simp only [rootAt,hidden,tab_in _ _ g]

theorem outside_id (u : HI.Capture.Ready s Z t a ds w)
    (c : Contacts h₀ t a ps) (i : ↥(maxima s Z t a)) :
    realEnd w.1 ≤ (key₀) (.inl i) := by
  rw [handle,lookupBud_eq c]
  obtain ⟨q,m,_,_,eq⟩ := bud_spec c i
  rw [eq,u.grading.real_end]
  obtain ⟨_,_,_,h,_⟩ := u.grading.which (retained_iff_positive.mp m).1
  exact le_trans (by rw [start_eq u.grading.chart];omega) h

omit [Field F] [DecidableEq F] in
theorem direct_id (e : Stray s Z t a) : (key₀) (.inr e) = 2*e.val.val := by
  simp [handle,lookupBud,HI.ident,leg]

end

/-! Charges for terminal visibility flags, stage truncation and the
direct construction of stray records. -/
section
variable {w₀ : X → Atlas F} {x₀ : X → Depot F} {i j : X → ℕ} {z₁ : X → Mem Bool}

theorem fixed_idle : Fixed F (fun _ : X => idle F) :=
  (Fixed.num 0).pair fixed_silent.empty

theorem fixed_solo (u : Fixed F w₀) (l : Fixed F i) :
    Fixed F (fun y => solo (w₀ y) (i y)) :=
  (Fixed.num 1).pair ((((Fixed.bit false).empty.put (l.quot (.num 2)) (.bit true)).pair
    (fixed_basePoint (fixed_tagAt u (l.inc (.num 1))) (.lit 1))).empty)

theorem fixed_rootAt (u : Fixed F w₀) (v : Fixed F x₀) (z : Fixed F z₁)
    (l : Fixed F i) (m : Fixed F j) :
    Fixed F (fun y => rootAt (w₀ y) (x₀ y) (z₁ y) (i y) (j y)) := by
  have r := (Fixed.num 2).times (fixed_last u.fst).fst.fst.fst
  have p := ((l.rem (.num 2)).eq (.num 0)).both (m.eq (.num 1))
  have e : Fixed F (fun y => decide (i y%2 = 0 ∧ j y = 1)) :=
    p.congr (fun _ => by simp)
  exact (z.get l).branch fixed_idle ((l.lt r).by_test
    (e.by_test (fixed_solo u l) fixed_idle)
    ((m.atMost (u.snd.snd.get l).clip).by_test ((v.get l).get m) fixed_idle))

def exposeBill (w : Atlas F) := ((w.1.1.2:ℝ)+1)*((stride w:ℝ)+1)

theorem paid_expose (w : ι → Atlas F) (v : ι → Depot F) :
    Paid F (fun i => (w i,v i)) (fun i => expose (w i) (v i)) (fun i => exposeBill (w i)) := by
  let T := fun i => exposeBill (w i)
  have b : Budget T := fun i => one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  have g := Fixed.var (F := F) (X := Atlas F)
  have u := Fixed.var (F := F) (X := (Atlas F × ℕ) × ℕ)
  have k := (fixed_belongs u.fst.fst.fst u.snd u.fst.snd).eq (.num 0)
  have l : Paid F w (fun i => hidden (w i)) T :=
    Fixed.flags g.fst.fst.snd g.fst.fst.fst k.neg w b (by
      intro i
      unfold T exposeBill
      gcongr
      · simp
      · exact_mod_cast (show (w i).1.1.1 ≤ stride (w i) by unfold stride;omega))
  let R := Atlas F × Depot F × Mem Bool
  have x := Fixed.var (F := F) (X := R)
  have y := Fixed.var (F := F) (X := (R × ℕ) × ℕ)
  have d := Paid.input (F := F) (a := fun i => (w i,v i)) (T := T)
  apply (d.fst.pair (d.snd.pair (d.fst.seq l))).seq
  apply Fixed.grid x.fst.fst.fst.snd ((fixed_stride x.fst).inc (.num 1))
    fixed_idle (fixed_rootAt y.fst.fst.fst y.fst.fst.snd.fst y.fst.fst.snd.snd y.fst.snd y.snd)
    _ b
  intro i
  dsimp only [T,exposeBill]
  push_cast
  have a := Nat.cast_nonneg (α := ℝ) (w i).1.1.2
  have t := Nat.cast_nonneg (α := ℝ) (stride (w i))
  refine ⟨?_,?_,?_⟩ <;> nlinarith

end

/-! Only genuine physical group handles can contain nonempty root
records. An inherited bud is decoded through its maximal positive wall. -/
section
variable {h₀ : UMP.Augment.Completed A s Z}

theorem RecordsAt.domain (v : RecordsAt o stock)
    (h : HI.Capture.Ready s Z t a ds w) (c : Contacts h₀ t a ps)
    (u : j₀ < w.1.1.2) (pos : 0 < k) (cap : k ≤ stride w)
    (nz : 0 < (expose w stock j₀ k).1) : ∃ i, (key₀) i = j₀ := by
  rw [exposed u cap,rootAt] at nz
  by_cases b : inside w j₀ = true
  · simp [b,idle] at nz
  rw [ite_eq_right b,h.grading.real_end] at nz
  split at nz
  · rename_i hr
    split at nz
    · rename_i g
      let e : Fin n := ⟨j₀/2,by omega⟩
      have eq : HI.ident (.inl (e,false) : Node n r N) = j₀ := by
        change 2*(j₀/2)+0 = _;omega
      have x := (outside_iff h (.inl (e,false))).mp (by rw [eq];exact Bool.eq_false_iff.mpr b)
      exact ⟨.inr ⟨e,x⟩,(direct_id ⟨e,x⟩).trans (by dsimp [e];omega)⟩
    · simp [idle] at nz
  · split at nz
    · obtain ⟨q,m,eq⟩ := v.origins j₀ k pos (by
        rw [stride,h.grading.chart.height] at cap;exact cap) nz
      obtain ⟨i,z⟩ := from_bud h c m (by rw [eq];exact Bool.eq_false_iff.mpr b)
      exact ⟨.inl i,z.trans eq⟩
    · simp [idle] at nz

theorem stage_iff (h : HI.Capture.Ready s Z t a ds w) (c : Contacts h₀ t a ps)
    (i : ↥(maxima s Z t a)) (cap : k ≤ stride w) :
    k ≤ readCutoff s Z t a (.inl i) ↔
    k ≤ (localSupport univ i.val).card ∧ k ≤ (w.2.2 ((key₀) (.inl i))).toNat := by
  have e : stride w - (w.2.2 ((key₀) (.inl i))).toNat = (st₀) (.inl i) :=
    (handle_info c h (.inl i)).1
  have b : stride w = 2*a+1 := by rw [stride,h.grading.chart.height]
  rw [readCutoff,readBlock,le_min_iff,← e,← b]
  omega

/-! Checking the raw packet for a stray pair. Its column is the second
leg with the correct matrix orientation. -/
section
variable {e₀ : Stray s Z t a}

omit [DecidableEq F] in
theorem empty_list {f : UMP.Selection n → (Λ) → F} :
    OnList s Z t a (idle F) [] f :=
  ⟨rfl,fun i h => by simp at h⟩

theorem solo_record (u : HI.Capture.Ready s Z t a ds w) (e : Stray s Z t a) :
    OnList s Z t a (solo w (2*e.val.val)) [{e.val}] (safe o.vector (.inr e)) := by
  refine ⟨rfl,fun i hi => ?_⟩
  have v : i = 0 := by simpa using hi
  subst i
  change Relays _ _ _ _ (store (fun _ => false) (2*e.val.val/2) true,
    basePoint (tagAt w (2*e.val.val+1)) 1) {e.val} (safe o.vector (.inr e) {e.val})
  refine ⟨?_,?_⟩
  · intro i
    simp [store,Fin.ext_iff]
  · have p : Both s Z t a (strayAxis e true) := by
      unfold Both strayAxis tagged Named.tag
      cases (Reverse.setup s Z N).base (.inl (e.val,true)) <;>
        exact HI.Capture.Port.real _ _
    have b : coord HI.ident (strayAxis e true) = tagAt w (2*e.val.val+1) :=
      u.address (.inl (e.val,true))
    rw [← b,safe,ite_eq_right (singleton_ne_empty _)]
    exact codes_single p 1

theorem solo_list (c : Contacts h₀ t a ps) (lev : GoodLevels s Z t a)
    (u : HI.Capture.Ready s Z t a ds w) (e : Stray s Z t a)
    (pos : 0 < k) (cap : k ≤ stride w) :
    OnList s Z t a (expose w stock ((key₀) (.inr e)) k)
      ((mdS) (.inr e) k) (safe o.vector (.inr e)) := by
  have h : readCutoff s Z t a (.inr e) = 1 := by
    rw [readCutoff_eq c];exact stray_cutoff c lev e
  rw [exposed (handle_bound u _) cap,rootAt,handle_out u c,direct_id,u.grading.real_end]
  simp only [Bool.false_eq_true,ite_false,ite_eq_left
    (show 2*e.val.val < 2*n by omega),Nat.mul_mod_right,true_and]
  by_cases b : k = 1
  · subst k
    rw [ite_eq_left rfl,staged,dite_eq_left ⟨by decide,by omega⟩]
    exact solo_record u e
  · rw [ite_eq_right b,staged,dite_eq_right (by omega)]
    exact empty_list

end

/-! The root table combines exposed wall records and singletons. -/
theorem RecordsAt.matches (v : RecordsAt o stock)
    (h : HI.Capture.Ready s Z t a ds w) : Matches o w (expose w stock) := by
  obtain ⟨A,h₀,T,k,x,y,good,hit⟩ := h.grading.trace
  have c := scheduleLog_contacts h₀ good h.grading.cap hit
  have levels := schedule_levels h₀ good h.grading.cap (scheduleLog_hit hit).1
  refine ⟨?_,fun _ u _ p b nz => v.domain h c u p b nz⟩
  rintro (i|e) j pos cap
  · have z := v.stored i j pos (by rw [stride,h.grading.chart.height] at cap;exact cap)
    rw [exposed (handle_bound h _) cap,rootAt,handle_out h c,ite_eq_right (by decide),
      ite_eq_right (not_lt.mpr (outside_id h c i))]
    have cond := stage_iff h c i cap
    rw [staged]
    by_cases e₁ : j ≤ readCutoff s Z t a (.inl i)
    · obtain ⟨p,q⟩ := cond.mp e₁
      rw [ite_eq_left q,dite_eq_left ⟨pos,e₁⟩,WallOutput.lists,show j-1+1=j by omega]
      rw [original,ite_eq_left p] at z
      exact z
    rw [dite_eq_right (by omega)]
    split
    · rename_i hi
      rw [original,ite_eq_right (fun p => e₁ (cond.mpr ⟨p,hi⟩))] at z
      exact z
    · exact empty_list
  · exact solo_list c levels h e pos cap

end

end

/-! Root extraction preserves the cost bound over all longer distances. -/
section
open Route
variable {z₀ : Ordinary.State F} {d₀ : ℕ} {c₀ : HI.Simulation F}
variable {δ : ℝ} {g₀ : Generator F}

def Stores (z : Ordinary.State F) (d : ℕ) (v : Depot F) :=
  ∃ t ds x y, (logged z d).1 = .hit (t,ds) (d/2) x y ∧
    ∃ o : WallOutput (pairsAt z.1 z.2) (unitsAt z.1 z.2) t (d/2),
      o.Local (ds.map Step2.pivot) ∧ RecordsAt o v

structure Cache (F : Type) [Field F] [DecidableEq F] where
  sim : HI.Simulation F
  read : Atlas F → Depot F
  spec : ∀ z d, Tall z d → Stores z d (read (atlas sim z d))

namespace Cache
variable {p : Cache F}

def collect (p : Cache F) : Collect F where
  sim := p.sim
  read w := expose w (p.read w)
  spec z d h := by
    obtain ⟨t,ds,x,y,e,o,u,m⟩ := p.spec z d h
    exact ⟨t,ds,x,y,e,o,u,m.matches (atlas_ok p.sim h e)⟩

def Fast (p : Cache F) (δ : ℝ) :=
  Paid F (fun i : Tower F => atlas p.sim i.val.1 i.val.2)
    (fun i => p.read (atlas p.sim i.val.1 i.val.2)) (Bands.charge δ)

theorem expose_le (h : Tall z₀ d₀) (c : HI.Simulation F) :
    exposeBill (atlas c z₀ d₀) ≤ 12 * amount z₀ := by
  have l : HI.Capture.extent z₀ + 1 ≤ 6 * spanSize z₀.1 := by
    have := h.pos
    unfold HI.Capture.extent HI.reserve HI.span spanSize;omega
  have m : 2*(d₀/2)+1+1 ≤ 2*z₀.1.rows := by have := brief h; omega
  have q := Nat.mul_le_mul l m
  have e : (HI.Capture.extent z₀+1)*(2*(d₀/2)+1+1) ≤
      12*(z₀.1.rows*spanSize z₀.1) := q.trans_eq (by ring)
  unfold exposeBill amount
  exact_mod_cast e

theorem Fast.collect (u : p.Fast δ) : p.collect.Fast δ := by
  apply (Paid.input.pair u).seq
  apply (paid_expose _ _).grow 12
  intro i
  rw [show ((12:ℕ):ℝ) = 12 by norm_num]
  exact (expose_le i.property _).trans (mul_le_mul_of_nonneg_left
    ((load_le _).trans (load_budget δ i)) (by norm_num))

theorem Fast.menu (u : p.Fast δ) (hδ : 0 < δ) :
    MenuCost (2+δ) (oneRate (2+δ)) (HI.first F) p.collect.generator.builder.higher.install :=
  u.collect.menu hδ
end Cache

end

/-! The registration order is computed by the scan that collected the positive cuts. -/
section
variable {H C D : Static.Wall n r N} {i j l : ℕ}
    {p q : Node n r N × Node n r N} {stock : Depot F}
local notation "δ₀" => UMP.Frozen.Chart.positivePart (Config.frozen (Reverse.setup s Z N) t a)
local notation "δ₁" => keptPairs s Z t a
local notation "sub₀" => cuts s Z t a
local notation "tr₀" => ds.map Step2.pivot

def countAt (w : Atlas F) := w.1.2.2.2.1
def socket (w : Atlas F) (i : ℕ) := w.1.2.2.2.2 i % w.1.1.2

structure Ordered (s : Selection n) (Z : Selection r) (t : UMP.HI.State (Node n r N) F)
    (a : ℕ) (ds : List (Step2 (Node n r N))) (w : Atlas F) where
  ready : HI.Capture.Ready s Z t a ds w
  names : Fin (countAt w) ≃ ↥(cuts s Z t a)
  lookup : ∀ i, t.tick (names i).val = clock w.1 i.val ∧
      ∀ z, HI.Capture.cell w.1 i.val (HI.ident z) = true ↔ z ∈ (names i).val
  sorted : ∀ i j, i < j → j < countAt w → clock w.1 i ≤ clock w.1 j

open Route
theorem chronological (c : HI.Simulation F) {z : Ordinary.State F} {d : ℕ}
    {v : UMP.HI.State (Node z.1.pairs z.1.rows (HI.reserve z)) F}
    {ls : List (Step2 (Node z.1.pairs z.1.rows (HI.reserve z)))}
    {x y : Node z.1.pairs z.1.rows (HI.reserve z)}
    (e : Tall z d) (hit : (logged z d).1 = .hit (v,ls) (d/2) x y) :
    Nonempty (Ordered (pairsAt z.1 z.2) (unitsAt z.1 z.2) v (d/2) ls (atlas c z d)) := by
  have h := atlas_ok c e hit
  obtain ⟨eq,loc⟩ := h.grading.chart.lookup
  refine ⟨⟨h,eq,loc,?_⟩⟩
  intro i j l p
  apply Nat.div_le_div_right
  let f := accepts (HI.Capture.extent z) (changes (d/2) (HI.Capture.extent z) (extract c z d))
  exact (increasing f (d/2 * HI.Capture.extent z) i j l p).le

namespace Ordered
variable (h : Ordered s Z t a ds w)

def index (J : ↥(sub₀)) := (h.names.symm J).val

theorem where_at (J : ↥(sub₀)) :
    t.tick J.val = clock w.1 (h.index J) ∧
      ∀ z, HI.Capture.cell w.1 (h.index J) (HI.ident z) = true ↔ z ∈ J.val := by
  simpa only [index,Equiv.apply_symm_apply] using h.lookup (h.names.symm J)

theorem at_eq (i : Fin (countAt w)) : h.index (h.names i) = i.val := by
  simp [index]

theorem bound (J : ↥(sub₀)) : h.index J < countAt w := (h.names.symm J).isLt

theorem strict {J K : ↥(sub₀)} (lt : J.val ⊂ K.val) :
    h.index J < h.index K := by
  obtain ⟨A,h₀,T,d,x,y,g,hit⟩ := h.ready.grading.trace
  have t₀ := logged_tick_strict h₀ g h.ready.grading.cap hit J.property K.property lt
  rw [(h.where_at J).1,(h.where_at K).1] at t₀
  rcases lt_trichotomy (h.index J) (h.index K) with l|e|l
  · exact l
  · exact (lt_irrefl _ (e ▸ t₀)).elim
  · exact (t₀.not_ge (h.sorted _ _ l (h.bound _))).elim
end Ordered

end

end NR53.Ladder.Wall
