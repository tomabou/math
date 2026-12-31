import NR53.BandLabels
import UMP.HIShellDecodeRead
import NR53.TightWindow
import NR53.HIEntry
import UMP.HIShellDecodeBuilt
import NR53.Bands
import NR53.LadBound
import NR53.BandTips
import NR53.ThirdWalk

/-! Two scalar comparisons per incidence suffice to associate every
record in the selected product with its terminal support. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder.Bands
open Finset UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout
open UMP.Root.UnitStep.Stack
variable {I W F : Type} {n r a b : ℕ} {L st tip : I → ℕ} {m : Menu I n}
  {Z : Finset (Fin r)}
variable [Fintype I] [LinearOrder I]

section
variable {q : Catalog} {code : I → ℕ} {p : Index L m} {out : Output}
local notation "D" => model L m st tip a Z
local notation "B" => Band L m st tip a Z
variable [Field F] [DecidableEq F]
local notation "T" => bandStack F L m st tip a Z
local notation "Y" => Band L m st tip a Z (a+1)

theorem gather_mem {ps : List ((D).Word F (a+1))} :
    p ∈ gather a (T) ps ↔ ∃ t : (D).Word F (a+1), t ∈ ps ∧ ∃ v, (T).grid.points a t.1.1 t.1.2 t.2 v = .inl p := by
  induction ps with
  | nil =>
    constructor
    · intro e;exact (notMem_empty p e).elim
    · rintro ⟨t,h,_⟩;exact (List.not_mem_nil h).elim
  | cons t ps ih =>
    change p ∈ entrances _ ∪ gather a (T) ps ↔ _
    rw [mem_union,entrances_mem,ih]
    constructor
    · rintro (v|⟨u,h,v⟩)
      · exact ⟨t,List.mem_cons_self,v⟩
      · exact ⟨u,List.mem_cons_of_mem _ h,v⟩
    · rintro ⟨u,h,v⟩
      rcases List.mem_cons.mp h with rfl|h
      · exact Or.inl v
      · exact Or.inr ⟨_,h,v⟩

omit [Fintype I] [LinearOrder I] in
theorem token_idx {k : ℕ} (hk : k < out.1) (u : Fin 2) (j : Fin (2*a+1+1)) :
    ∃ i < batchSize (a,out,q), atTag (a,out,q) i = token a q (out.2 k) j.val u.val := by
  have w : 0 < bands a := by unfold bands;omega
  have jl : j.val < bands a := j.isLt
  let z := j.val + bands a*k
  have hl : z < out.1*bands a := by
    rw [Nat.mul_comm]
    exact lt_of_lt_of_le (show z < bands a*(k+1) by rw [Nat.mul_succ];unfold z;omega)
      (Nat.mul_le_mul_left _ hk)
  refine ⟨u.val+2*z,?_,?_⟩
  · change _ < out.1*bands a*2
    omega
  · simp only [atTag,Nat.add_mul_div_left _ _ (show 0 < 2 by decide),
      Nat.div_eq_of_lt u.isLt,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt u.isLt,
      z,Nat.add_mul_div_left _ _ w,Nat.div_eq_of_lt jl,Nat.mod_eq_of_lt jl]

set_option maxHeartbeats 600000 in
theorem Tagged.reads {ps : List ((D).Word F (a+1))} (h : Tagged code q L m st tip a Z)
    (written : (D).Records (F := F) (a+1) b out ps) :
    Reads code (a,out,q) (gather a (T) (ps.take (b*b))) := by
  have count : out.1 = (ps.take (b*b)).length := written.count
  have step (k : ℕ) (hk : k < (ps.take (b*b)).length)
      (u : Fin 2) (l : Fin (2*a+1+1)) :=
    h.fetch (F := F) (e := (ps.take (b*b))[k].1.1)
      (f := (ps.take (b*b))[k].1.2) (p := (ps.take (b*b))[k].2) (written.entry k hk) l u
  constructor
  · intro i hi ok
    let w := bands a
    have wp : 0 < w := by unfold w bands;omega
    change i < out.1*w*2 at hi
    have hk : i/2/w < (ps.take (b*b)).length := by
      rw [← count,Nat.div_lt_iff_lt_mul wp,Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      exact hi
    let l : Fin (2*a+1+1) := ⟨i/2%w,Nat.mod_lt _ wp⟩
    let u : Fin 2 := ⟨i%2,Nat.mod_lt _ (by decide)⟩
    have read := step _ hk u l
    let t := (ps.take (b*b))[i/2/w]
    change proper code (atTag (a,out,q) i) ((T).grid.points a t.1.1 t.1.2 t.2 (u,l)) at read
    cases e : (T).grid.points a t.1.1 t.1.2 t.2 (u,l) with
    | inl p =>
      rw [e] at read
      exact ⟨p,gather_mem.mpr ⟨t,List.getElem_mem hk,_,e⟩,read⟩
    | inr p =>
      rw [e] at read
      exact Bool.noConfusion (ok.symm.trans read)
  · intro p hp
    obtain ⟨t,ht,⟨u,l⟩,e⟩ := gather_mem.mp hp
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp ht
    obtain ⟨i,hi,eq⟩ := token_idx (q := q) (out := out) (hk.trans_eq count.symm) u l
    have read := step _ hk u l
    refine ⟨i,hi,?_⟩
    rw [eq]
    exact (congrArg (proper code (token a q (out.2 k) l.val u.val)) e).mp read

end

/-! Tightness from the history supplies a block of actual shortest
augmentations. A nonfull block certifies the increased distance. -/
section
variable [Field F] {g : Fin n → I} {x : I → UMP.Selection n → W → F}
    {A : UMP.PairMatrix F r n} {s : UMP.Selection n}
variable {B₀ : Table I (W → F) F r}
open Ordinary
variable {t : UMP.Selection n} {Y : Finset (Fin r)} {k : ℕ}
    {w : UMP.HI.Face.Stair.Tape I n}

theorem ready (h : Completed A s Z) (lo : Lower A s Z (2*a+1)) :
    UMP.Layers.Ready A a s := by
  refine ⟨HI.independent.mp h.free,fun v gain => ?_⟩
  have e := endpoint_lower h (HI.independent.mpr gain.1) lo
  rwa [gain.2,Nat.add_sub_cancel_left,Nat.one_mul] at e

theorem from_history (h : Completed A s Z) (lo : Lower A s Z (2*a+1))
    (hit : ∃ V U, Augment A s Z V U ∧ distance s V = 2*a+1)
    (c : Contracts B₀ g x (HI.completed.mp h) a) (law : Law B₀)
    (sp : Spans g m x F) (pos : 0 < b) (le : k ≤ b*b)
    (run : History B₀ g m x Z a s k t Y w)
    (endpt : k < b*b → ¬∃ u V v, UMP.HI.Face.Stair.Trial B₀ g m x w Z a s t Y u V v) :
    Window A s Z t Y (2*a+1) k ∧ k ≤ b*b ∧ (b*b ≤ k ∨ Lower A t Y (2*a+1+1)) := by
  have rd := ready h lo
  obtain ⟨num,d,pivot⟩ := published g rd (run.sound rd c).1
  obtain ⟨sub,complete⟩ := (UMP.Dictionary.pivot_iff (HI.completed.mp h)).mp pivot
  have good := HI.completed.mpr complete
  have card : t.card = s.card+k := by
    have := h.2
    have := good.2
    have := card_sdiff_add_card_eq_card sub
    omega
  have post : b*b ≤ k ∨ Lower A t Y (2*a+1+1) := by
    rcases le_or_gt (b*b) k with full|lt
    · exact Or.inl full
    obtain ⟨_,_,_,_,l,_,seg,_⟩ := run.close rd c law sp (endpt lt)
    exact Or.inr (fun _ _ e => (show 2*a+1+1 ≤ 2*(a+1)+1 by omega).trans
      (seg.ready.2 _ (HI.gain good e)))
  refine ⟨Window.of_endpoint h good sub lo (by omega) ?_ card d,le,post⟩
  rcases post with full|next
  · exact lt_of_lt_of_le (Nat.mul_pos pos pos) full
  by_contra! no
  have zero : distance s t = 0 := by rw [show distance s t = _ from d,Nat.eq_zero_of_le_zero no,Nat.zero_mul]
  obtain ⟨rfl,rfl⟩ := equal_of_zero h good sub zero
  obtain ⟨V,U,gain,len⟩ := hit
  have := next V U gain
  omega

end

/-! At even grades the low side injects into the row set. At odd
grades this holds for the high side. This bounds the smaller dimension
using only the row count, including when the matrix is very wide. -/
section
local notation "D" => model L m st tip a Z
local notation "B" => Band L m st tip a Z

section
open Sum
variable {X : Type} [Fintype X]

omit [Fintype I] [LinearOrder I] in
theorem col_zero (bits : ∀ i, tip i ≤ 1) (u : Col L m tip) :
    bit tip (col (r := r) u) = 0 := by
  rcases u with p|p
  all_goals
    have h := bits p.val.1
    have e : UMP.HI.Face.Stair.Layout.offset p.val % 2 = 1 - tip p.val.1 := p.property
    change (if UMP.HI.Face.Stair.Layout.offset p.val % 2 = tip p.val.1 then 1 else 0) = 0
    split <;> omega

omit [LinearOrder I] in
theorem inject (bits : ∀ i, tip i ≤ 1) (f : X → Cell L m r)
    (inj : Function.Injective f) {k : ℕ} (par : ∀ u, (k + bit tip (f u))%2 = 1)
    (ev : k%2 = 0) : Fintype.card X ≤ Fintype.card (Row L m tip r) := by
  have h (u : X) : ∃ v : Row L m tip r, row v = f u := by
    have e := classify_roundtrip bits (f u)
    cases h : classify bits (f u) with
    | inl v => rw [h] at e;exact ⟨v,e⟩
    | inr v =>
      rw [h] at e
      change col v = f u at e
      have w := par u
      rw [← e,col_zero bits] at w
      omega
  choose g hg using h
  refine Fintype.card_le_of_injective g (fun i j eq => inj ?_)
  rw [← hg i,← hg j,eq]

theorem short (cap : ∀ i, st i + L i ≤ 2*a+1) (bits : ∀ i, tip i ≤ 1)
    (sz : Fintype.card (Row L m tip r) ≤ 6*r) (i : ℕ) (u : i < a+1) :
    min ((D).width i) ((D).width (i+1)) ≤ 6*r := by
  rw [← (D).count,← (D).count]
  have l : i ≤ a := by omega
  by_cases even : i%2 = 0
  · have h : Fintype.card ((B) i) ≤ Fintype.card (Row L m tip r) :=
      inject bits _ (low_injective i l) (low_parity cap i l) even
    exact min_le_of_left_le (h.trans sz)
  · have h : Fintype.card ((B) (i+1)) ≤ Fintype.card (Row L m tip r) :=
      inject bits _ (high_injective i) (high_parity cap i l) (by omega)
    exact min_le_of_right_le (h.trans sz)

end

/-! Area and side bounds for the actual complementary bands, including
the duplicated central endpoints and the original source cells. -/
section
variable [Field F] {g : Fin n → I} {x : I → UMP.Selection n → W → F}
    {A : UMP.PairMatrix F r n} {s : UMP.Selection n}

theorem sizes (cap : ∀ i, st i + L i ≤ 2*a+1) (ind : UMP.Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i)) :
    (D).area (a+1) ≤ 30*((2*n:ℕ):ℝ)*r ∧
    (D).totalWidth (a+1) ≤ 6*r+5*(2*n) := by
  have bits : ∀ i, tip i ≤ 1 := fun i => (P i).bt
  obtain ⟨area,width⟩ := panel_area ind P Q a st
  have h (j : ℕ) : (D).width j = Fintype.card ((B) j) := ((D).count j).symm
  have z : (∑ j ∈ range (a+1), (D).width j * (D).width (j+1)) ≤
      30*(2*n)*r := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply le_trans _ area
    apply sum_le_sum
    intro j _
    rw [h,h]
    exact (band_strip (m := m) cap bits Z j).1
  refine ⟨?_,?_⟩
  · unfold Scheme.area
    exact_mod_cast z
  · unfold Scheme.totalWidth
    rw [← Fin.sum_univ_eq_sum_range]
    apply le_trans _ width
    apply sum_le_sum
    intro j _
    rw [h];exact (band_strip (m := m) cap bits Z j).2

theorem bottom : (D).width 0 ≤ r := by
  have u : Fintype.card ((B) 0) ≤ r := by
    have e : Function.Injective (fun x : (B) 0 => (x.val : Fin r)) :=
      fun _ _ he => Subtype.ext he
    exact (Fintype.card_le_of_injective _ e).trans (Fintype.card_fin _).le
  exact ((D).count 0).symm.le.trans u

theorem bounds {N : ℕ} (cap : ∀ i, st i + L i ≤ 2*a+1) (ind : UMP.Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (l : r ≤ N) (w : 2*n ≤ N) (pos : 0 < b) (sz : (a+1)*(b*b) ≤ r) :
    (D).Bound b (a+1) r N ∧ (∀ j ≤ a+1, (D).width j ≤ 12*N) := by
  obtain ⟨u,v⟩ := sizes (Z := Z) cap ind P Q
  have h := bottom (L := L) (m := m) (st := st) (tip := tip) (Z := Z) (a := a)
  have bits := fun i => (P i).bt
  have g := (UMP.HI.Face.Stair.Layout.area ind P Q).2.1
  have v' : (D).totalWidth (a+1) ≤ 6*r+5*N := by omega
  have e : ((2*n:ℕ):ℝ) ≤ N := by exact_mod_cast w
  have u' : (D).area (a+1) ≤ 30*(N:ℝ)*r := u.trans (by gcongr)
  exact ⟨⟨pos,(Nat.le_mul_of_pos_left _ (Nat.succ_pos a)).trans sz,l,
    Scheme.side_le sz pos l h v',u',short cap bits g⟩,Scheme.bound_width l h v'⟩

/-! Instantiating the graded-table sweep without a full-rank hypothesis.
The rate uses r+2n even if the row count exceeds the column count. -/
section
open UMP.Shell.Chain
variable [DecidableEq F] {B₀ : Table I (W → F) F r}

theorem visits (cap : ∀ i, st i + L i ≤ 2*a+1) (ind : UMP.Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (grade : Complementary (2*a+1) (stage st (2*a+1)) B₀)
    (skew : ∀ u v, B₀ u v = -B₀ v u) (hr : 0 < r) :
    (bandSweep st tip a Z (table B₀ x L m)).visits ≤ 324*(r+2*n)*r := by
  have e := bandSound (F := F) (Z := Z) (m := m) (tip := tip) cap
  have alt : ∀ u v, table B₀ x L m u v = -table B₀ x L m v u :=
    fun u v => full_skew skew (locate x u) (locate x v)
  obtain ⟨_,_,_,_,_,c⟩ := e.listed (table B₀ x L m) (physical_grade x cap grade)
    alt (fun _ => true) (centralPairs L m st tip a Z)
  have v := c.trans (band_bill cap ind P Q Z)
  exact v.trans (by nlinarith)

abbrev data (b : ℕ) (qs : ListData) (y : Rack F) (r n a : ℕ) : Initial F :=
  (((a+1,b),12*(r+2*n),qs),y)

theorem loaded (cap : ∀ i, st i + L i ≤ 2*a+1) (ind : UMP.Independent A s)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (grade : Complementary (2*a+1) (stage st (2*a+1)) B₀)
    (skew : ∀ u v, B₀ u v = -B₀ v u)
    (pos : 0 < b) (sz : (a+1)*(b*b) ≤ r)
    {qs : ListData} {y : Rack F}
    (raw : (D).Raw (a+1) y (table B₀ x L m))
    (count : (centralPairs L m st tip a Z).length = qs.1)
    (list : (D).Lists (a+1) qs.2 0 (centralPairs L m st tip a Z)) :
    Sized (data b qs y r n a) r (r+2*n) ∧
      (D).Records (a+1) b (run (data b qs y r n a))
        (bandSweep st tip a Z (table B₀ x L m)).pivots := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) sz
  obtain ⟨g,e⟩ := bounds (Z := Z) cap ind P Q
    (Nat.le_add_right r (2*n)) (Nat.le_add_left (2*n) r) pos sz
  have c := center_bound (L := L) (m := m) (st := st) (tip := tip) (a := a) (Z := Z)
  have w : (centralPairs L m st tip a Z).length ≤ 32*(r+2*n) :=
    c.trans ((e _ le_rfl).trans (by omega))
  have u : (D).Input (a+1) b (data b qs y r n a) (table B₀ x L m)
      (centralPairs L m st tip a Z) :=
    ⟨rfl,pos,fun i h => e i h.le,raw,count,list,central⟩
  have r₀ := canonical (st := st) (tip := tip) (a := a) (Z := Z) (table B₀ x L m)
  exact ⟨⟨_,_,_,_,_,_,u,r₀,g,show 12*(r+2*n) ≤ 32*(r+2*n) by omega,w,
    visits cap ind P Q grade skew hr⟩,u.records r₀⟩

end

end

end

/-! Readback for any capped run. A certificate of saturation is needed
only in the case where the cap has not been reached. -/
section

theorem initial_steps {R V T M : Type} {d : Device R V T M} {h : M → R → R → T → Prop}
    {u v : M} {ps : List (UMP.Root.UnitStep.Stack.Path R T)} (c : Steps d h u ps v) (l : ℕ) :
    ∃ w, Steps d h u (ps.take l) w ∧ (ps.length ≤ l → w = v) := by
  induction c generalizing l with
  | done => rw [List.take_nil];exact ⟨_,.done _,fun _ => rfl⟩
  | more yes _ ih =>
    cases l with
    | zero => exact ⟨_,.done _,by simp⟩
    | succ l =>
      obtain ⟨w,k,e⟩ := ih l
      exact ⟨w,.more yes k,fun q => e (Nat.le_of_succ_le_succ q)⟩

variable [Field F] {g : Fin n → I} {x : I → UMP.Selection n → W → F}
    {A : UMP.PairMatrix F r n} {s : UMP.Selection n}

open UMP.Shell.Chain
variable [DecidableEq F] {B₀ : Table I (W → F) F r}

set_option maxHeartbeats 800000 in
theorem decode_prefix (s : UMP.Selection n) (Z : Finset (Fin r)) (b : ℕ)
    (ok : Genuine g L m) (nd : ∀ i j, (m i j).Nodup)
    (law : Law B₀) (cap : ∀ i, st i + L i ≤ 2*a+1) (bits : ∀ i, tip i ≤ 1)
    (grade : Complementary (2*a+1) (stage st (2*a+1)) B₀)
    (bi : Complementary 1 (exterior tip) B₀) (x : I → UMP.Selection n → W → F) :
    let t := bandStack F L m st tip a Z
    let G := table B₀ x L m
    let z := bandSweep st tip a Z G
    let ps := z.pivots.take (b*b)
    ∃ y, Steps t.d t.chain (t.load G fun _ => true) ps y ∧
      t.mask (t.load G fun _ => true) = (fun _ => true) ∧
      let out := readStack s a t ps y
      ∃ w, History B₀ g m x Z a s ps.length out.1 out.2 w ∧
        (ps.length < b*b → ¬∃ u Y v, UMP.HI.Face.Stair.Trial B₀ g m x w Z a s out.1 out.2 u Y v) := by
  intro t G z ps
  have mem := (centralPairs_spec L m st tip a Z).2
  have read : Unroll a (Batch a) t (centralPairs L m st tip a Z) :=
    layout_unroll (bandOrder L m st tip a Z) _ mem
  have cover : Rolls st tip a (Batch a) t (centralPairs L m st tip a Z) :=
    layout_rolls cap (bandOrder L m st tip a Z) _ mem
  have sound := bandSound (F := F) (Z := Z) (m := m) (tip := tip) cap
  have tight := physical_grade (m := m) x cap grade
  have skew : ∀ i j, G i j = -G j i := fun i j =>
    full_skew law.skew (locate x i) (locate x j)
  obtain ⟨mask,sub,steps,_,stop,_⟩ := sound.listed G tight skew (fun _ => true)
    (centralPairs L m st tip a Z)
  change Steps t.d t.chain (t.load G fun _ => true) z.pivots z.table at steps
  obtain ⟨y,pre,eq⟩ := initial_steps steps (b*b)
  refine ⟨y,pre,mask,?_⟩
  intro out
  have init : SourceMask t (t.load G fun _ => true) Z := by
    intro p
    change (bandStack F L m st tip a Z).mask _ p = true ↔ _
    rw [mask]
    exact ⟨fun _ => p.property,fun _ => rfl⟩
  have result := AtTape.steps nd law (batch_card a) read sound.panels pre
    (fun p hp => sub.subset (List.mem_map.mpr ⟨p,List.mem_of_mem_take hp,rfl⟩))
    (AtTape.init ok B₀ x Z a s) init (sound.loaded G _) tight skew
  rw [zero_add] at result
  obtain ⟨u,V,w,h,keys,last,after⟩ := result
  rw [occupied_init,empty_union] at keys
  change _ = gather a t ps at keys
  have output : out = (u,V) := by
    unfold out readStack
    rw [← keys,tips_occupied,symmDiff_symmDiff_cancel_left,mask_output last h.old]
  rw [output]
  refine ⟨w,h.run,fun ht => h.stopped cap bits grade bi (batch_card a) cover last after ?_⟩
  have le : z.pivots.length ≤ b*b := by
    rw [show ps = z.pivots.take (b*b) from rfl,List.length_take] at ht
    omega
  rw [eq le,List.take_of_length_le le]
  exact stop

end

/-! Capped block specification on the untrimmed physical matrix. -/
section
variable [Field F] {g : Fin n → I} {x : I → UMP.Selection n → W → F}
    {A : UMP.PairMatrix F r n} {s : UMP.Selection n}
open UMP.Shell.Chain
variable [DecidableEq F] {B₀ : Table I (W → F) F r}
open Ordinary

set_option maxHeartbeats 600000 in
theorem window (h : Completed A s Z) (lo : Lower A s Z (2*a+1))
    (hit : ∃ V U, Augment A s Z V U ∧ distance s V = 2*a+1)
    (c : Contracts B₀ g x (HI.completed.mp h) a)
    (ok : Genuine g L m) (nd : ∀ i j, (m i j).Nodup)
    (law : Law B₀) (cap : ∀ i, st i + L i ≤ 2*a+1) (bits : ∀ i, tip i ≤ 1)
    (grade : Complementary (2*a+1) (stage st (2*a+1)) B₀)
    (bi : Complementary 1 (exterior tip) B₀)
    (sp : Spans g m x F) (pos : 0 < b) :
    let t := bandStack F L m st tip a Z
    let G := table B₀ x L m
    let z := bandSweep st tip a Z G
    let ps := z.pivots.take (b*b)
    ∃ y, Steps t.d t.chain (t.load G fun _ => true) ps y ∧
      t.mask (t.load G fun _ => true) = (fun _ => true) ∧
      let out := readStack s a t ps y
      Window A s Z out.1 out.2 (2*a+1) ps.length ∧ ps.length ≤ b*b ∧
        (b*b ≤ ps.length ∨ Lower A out.1 out.2 (2*a+1+1)) := by
  intro t G z ps
  obtain ⟨y,pre,mask,w,run,term⟩ :=
    decode_prefix s Z b ok nd law cap bits grade bi x
  refine ⟨y,pre,mask,?_⟩
  intro out
  exact from_history h lo hit c law sp pos (by rw [List.length_take]; exact min_le_left _ _)
    run term

end

/-! Decode a prefix into original input IDs, including the original
row masks. Each leg of each selected path uses a separately stored address. -/
section
variable {q : Catalog} {code : I → ℕ} {p : Index L m} {out : Output}
local notation "D" => model L m st tip a Z
local notation "B" => Band L m st tip a Z
variable [Field F] [DecidableEq F]
local notation "T" => bandStack F L m st tip a Z
local notation "Y" => Band L m st tip a Z (a+1)
open Ordinary
variable {u : Answer} {m₀ : Mem ℕ} {s : Selection n}

def gone (r : ℕ) (m₀ : Mem ℕ) (out : Output) :=
  tab false r fun i => flagged out.1 fun j =>
    decide (m₀ i = (out.2 j 0).1) || decide (m₀ i = (out.2 j 0).2)

def readback (r n : ℕ) (u : Answer) (m₀ : Mem ℕ) (x : Indexing) : ℕ × Answer :=
  (x.2.1.1,tab false n fun i => u.1 i ^^ marked x n i,
    tab false r fun i => u.2 i && !gone r m₀ x.2.1 i)

omit [Fintype I] [LinearOrder I] [Field F] [DecidableEq F] in
theorem gone_iff (i : Fin r) :
    (¬ gone r m₀ out i.val = true) ↔ Scheme.avoids out (m₀ i.val) := by
  simp only [gone,tab_in _ _ i.isLt,flagged_iff,Bool.or_eq_true,decide_eq_true_eq,
    Scheme.avoids,ne_eq,not_exists,not_and,not_or]

open scoped symmDiff

set_option maxHeartbeats 600000 in
theorem readback_spec {ps : List ((D).Word F (a+1))}
    {y z : (T).M}
    (lab : Tagged code q L m st tip a Z) (inv : ∀ i : ↥Z, m₀ i.val = (D).addr 0 i)
    (j₀ : Greedy.Marks u.1 s) (z₀ : Greedy.Marks u.2 Z)
    (written : (D).Records (F := F) (a+1) b out ps)
    (run : Steps (T).d (T).chain z (ps.take (b*b)) y)
    (full : (T).mask z = fun _ => true) :
    let ans := readback r n u m₀ (a,out,q)
    let endpt := readStack s a (T) (ps.take (b*b)) y
    ans.1 = (ps.take (b*b)).length ∧
      Greedy.Marks ans.2.1 endpt.1 ∧ Greedy.Marks ans.2.2 endpt.2 := by
  intro ans endpt
  refine ⟨written.count,fun i => ?_,fun i => ?_⟩
  · change tab false n (fun j => u.1 j ^^ marked (a,out,q) n j) i.val = true ↔
      i ∈ s ∆ tips (gather a (T) (ps.take (b*b)))
    rw [tab_in _ _ i.isLt,mem_symmDiff,← j₀ i,← (lab.reads written).mark lab.inj i]
    cases u.1 i.val <;> cases marked (a,out,q) n i.val <;> simp
  · let mask : ↥Z → Bool := (T).mask y
    change tab false r (fun j => u.2 j && !gone r m₀ out j) i.val = true ↔
      i ∈ (Z.attach.filter fun j : ↥Z => mask j).image Subtype.val
    rw [tab_in _ _ i.isLt,Bool.and_eq_true,z₀,Bool.not_eq_true',← Bool.not_eq_true,
      gone_iff,mem_image]
    constructor
    · rintro ⟨hi,a⟩
      let v : ↥Z := ⟨i,hi⟩
      rw [show m₀ i.val = _ from inv v] at a
      exact ⟨v,mem_filter.mpr ⟨mem_attach _ _,(written.mask run full v).mpr a⟩,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      rw [inv v]
      exact ⟨v.property,(written.mask run full v).mp (mem_filter.mp hv).2⟩

end

end NR53.Ladder.Bands
