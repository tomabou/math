import NR53.WallOccurrence
import NR53.WallParents
import NR53.PreimageNames
import UMP.WallProbeSideTable
import NR53.SparseWall
import NR53.RatioBasis
import NR53.ReelIndex

/-! Scalar implementation of the registration lookup, including validation of the address. -/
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
variable {H C D : Static.Wall n r N} {i j l : ℕ}
    {p q : Node n r N × Node n r N} {stock : Depot F}
local notation "δ₀" => UMP.Frozen.Chart.positivePart (Config.frozen (Reverse.setup s Z N) t a)
local notation "δ₁" => keptPairs s Z t a
local notation "sub₀" => cuts s Z t a
local notation "tr₀" => ds.map Step2.pivot

section
variable {g : X → Atlas F} {m₀ : X → Mem ℕ} {z j₀ k₀ : X → ℕ}

theorem fixed_countAt (h : Fixed F g) : Fixed F (fun x => countAt (g x)) :=
  h.fst.snd.snd.snd.fst

theorem fixed_clock (h : Fixed F g) (j : Fixed F j₀) :
    Fixed F (fun x => clock (g x).1 (j₀ x)) :=
  (h.fst.snd.snd.snd.snd.get j).quot h.fst.fst.snd

theorem fixed_member (h : Fixed F g) (j : Fixed F j₀) (l : Fixed F z) :
    Fixed F (fun x => HI.Capture.cell (g x).1 (j₀ x) (z x)) :=
  (fixed_belongs h.fst (fixed_clock h j) l).eq ((fixed_socket h j).inc (.num 1))

theorem fixed_lookup (h : Fixed F g) (m : Fixed F m₀) (p : Fixed F k₀) (v : Fixed F z) :
    Fixed F (fun x => lookupIndex (g x) (m₀ x) (k₀ x) (z x)) := by
  let idx := fun x => m₀ x (k₀ x*(g x).1.1.2 + (belongs (g x).1 (k₀ x) (z x)-1))
  have j : Fixed F idx :=
    m.get ((p.times h.fst.fst.snd).inc ((fixed_belongs h.fst p v).dec (.num 1)))
  have q := (j.lt (fixed_countAt h)).both
    (((fixed_clock h j).eq p).both (fixed_member h j v))
  have t : Fixed F (fun x => decide (idx x < countAt (g x) ∧
      clock (g x).1 (idx x) = k₀ x ∧ HI.Capture.cell (g x).1 (idx x) (z x) = true)) :=
    q.congr (fun _ => by simp)
  exact t.by_test j (fixed_countAt h)

theorem paid_addresses (v : ι → Atlas F) (h : Budget U)
    (b : ∀ i, (countAt (v i):ℝ) ≤ U i) :
    Paid F v (fun i => addresses (v i)) U := by
  let x := Fixed.var (F := F) (X := Atlas F)
  let y := Fixed.var (F := F) (X := Atlas F × ℕ)
  exact Refine.paid_last (fixed_countAt x) (y.fst.fst.snd.snd.snd.snd.get y.snd) v h b

end

/-! Three grouped tables give child indices, direct coordinates and the local real support. -/
section

def numberReal (w : Atlas F) := realEnd w.1 / 2

def kidMap (w : Atlas F) := tab 0 (countAt w) (parentOf w)
def directMap (w : Atlas F) := tab 0 w.1.1.2 (home w 0)
def pairMap (w : Atlas F) (j : ℕ) :=
  occurrence w (j / numberReal w) (2*(j % numberReal w))

abbrev Directory := Mem Ids × Mem Ids × Mem Ids

def arrangeAll (w : Atlas F) : Directory :=
  (preimages (kidMap w) (countAt w),preimages (directMap w) w.1.1.2,
    preimages (pairMap w) (w.1.1.1 * numberReal w))

namespace Ordered
variable (h : Ordered s Z t a ds w)

include h in
theorem kid_iff (J : ↥(sub₀)) :
    C ∈ wallKids s Z t a J.val ↔ ExternalBuds.Child (δ₀) J.val C := by
  obtain ⟨_,h₀,_,_,_,_,g,hit⟩ := h.ready.grading.trace
  have c := scheduleLog_contacts h₀ g h.ready.grading.cap hit
  refine ⟨fun p => c.child_parent J.property ⟨C,p⟩,fun p => ?_⟩
  refine mem_filter.mpr ⟨mem_filter.mpr
    ⟨p.1,Finset.ssubset_iff_subset_ne.mp p.2.1⟩,?_⟩
  intro K m l
  obtain ⟨mk,b,e⟩ := mem_filter.mp m
  by_contra ne
  exact e (Subset.antisymm b (p.2.2 K mk (Finset.ssubset_iff_subset_ne.mpr ⟨l,ne⟩)))

def childId (J : ↥(sub₀)) (K : ↥(wallKids s Z t a J.val)) :=
  h.index ⟨K.val,(kid_data K).1⟩

theorem children_ids (J : ↥(sub₀)) :
    Names ((arrangeAll w).1 (h.index J)) (h.childId J) := by
  apply named_preimages (v := h.childId J) (fun K L e => Subtype.ext
    (congrArg (fun a : ↥(sub₀) => a.val) (h.index_inj (a₁ := ⟨K.val,(kid_data K).1⟩)
      (a₂ := ⟨L.val,(kid_data L).1⟩) e))) (fun K => h.bound ⟨K.val,(kid_data K).1⟩)
  intro i b
  rw [kidMap,tab_in _ _ b]
  let K := h.names ⟨i,b⟩
  have e : h.index K = i := h.at_eq _
  rw [← e,h.parent,← h.kid_iff]
  refine ⟨fun m => ⟨⟨K.val,m⟩,rfl⟩,?_⟩
  rintro ⟨L,u⟩
  have f : L.val = K.val := congrArg (fun a : ↥(sub₀) => a.val) (h.index_inj (a₁ := ⟨L.val,(kid_data L).1⟩) u)
  rw [← f];exact L.property

end Ordered

end

/-! Computing parent and direct indices uses at most one minimum over rounds per entry. The three grouping scans are linear. -/
section
variable {g : X → Atlas F} {m₀ : X → Mem ℕ} {z j₀ k₀ : X → ℕ}

theorem fixed_numberReal (h : Fixed F g) : Fixed F (fun i => numberReal (g i)) :=
  ((Fixed.num 2).times (fixed_last h.fst).fst.fst.fst).quot (.num 2)

theorem fixed_trialOwner (h : Fixed F g) (m : Fixed F m₀)
    {b : X → ℕ} (l : Fixed F b) (v : Fixed F z) (p : Fixed F k₀) :
    Fixed F (fun i => trialOwner (g i) (m₀ i) (b i) (z i) (k₀ i)) :=
  let u := fixed_lookup h m p v
  (l.atMost u).by_test u (fixed_countAt h)

structure DirBudget (w : Atlas F) (t : ℝ) : Prop where
  walls : (countAt w:ℝ) * ((w.1.1.1:ℝ)+1) ≤ t
  sites : (w.1.1.2:ℝ) * ((w.1.1.1:ℝ)+1) ≤ t
  pairs : ((w.1.1.1 * numberReal w:ℕ):ℝ) ≤ t

theorem paid_arrangeAll (v : ι → Atlas F) (h : Budget U) (d : ∀ i, DirBudget (v i) (U i)) :
    Paid F v (fun i => arrangeAll (v i)) U := by
  let B := Atlas F × Mem ℕ
  have b (i) : (countAt (v i):ℝ) ≤ U i :=
    (le_mul_of_one_le_right (by positivity) (by simp)).trans (d i).walls
  have p (i) : ((v i).1.1.2:ℝ) ≤ U i :=
    (le_mul_of_one_le_right (by positivity) (by simp)).trans (d i).sites
  let x := Fixed.var (F := F) (X := B)
  let y := Fixed.var (F := F) (X := B × ℕ)
  let z := Fixed.var (F := F) (X := (B × ℕ) × ℕ)
  have g := z.fst.fst.fst
  have j := z.fst.snd
  have q := (fixed_ticket g.fst (fixed_socket g j)).fst.dec (.num 1)
  have u := Paid.input.pair (paid_addresses v h b)
  have k : Paid F v (fun i => kidMap (v i)) U :=
    u.seq ((fixed_countAt x.fst).minTable x.fst.fst.fst.fst
      (fixed_countAt y.fst.fst)
      (fixed_trialOwner g z.fst.fst.snd (j.inc (.num 1)) q z.snd) _ h (fun i => (d i).walls))
  have t : Paid F v (fun i => directMap (v i)) U :=
    u.seq (x.fst.fst.fst.snd.minTable x.fst.fst.fst.fst (fixed_countAt y.fst.fst)
      (fixed_trialOwner g z.fst.fst.snd (.num 0) j z.snd) _ h (fun i => (d i).sites))
  have a := y.fst.snd.get y.snd
  have e := fixed_numberReal y.fst.fst
  exact ((Paid.input.pair k).seq ((fixed_countAt x.fst).preimages a _ h b)).pair
    (((Paid.input.pair t).seq (x.fst.fst.fst.snd.preimages a _ h p)).pair
      (u.seq ((x.fst.fst.fst.fst.times (fixed_numberReal x.fst)).preimages
        (fixed_lookup y.fst.fst y.fst.snd (y.snd.quot e)
          ((Fixed.num 2).times (y.snd.rem e))) _ h (fun i => (d i).pairs))))

end

/-! A birth bucket lists the real support once per pair and fixes the capacity without a scan of all pairs at each wall. -/
namespace Ordered
variable (h : Ordered s Z t a ds w)

include h in
theorem number_real : numberReal w = n := by
  rw [numberReal,h.ready.grading.real_end];omega

include h in
theorem on_pair (J : ↥(sub₀)) (i : Fin n) :
    i ∈ localSupport univ J.val ↔ Sum.inl (i,false) ∈ J.val := by
  obtain ⟨_,h₀,_,_,_,_,g,hit⟩ := h.ready.grading.trace
  have c := scheduleLog_contacts h₀ g h.ready.grading.cap hit
  simp only [localSupport,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨b,m⟩ => (c.src.real_complete J.property i b).mp m,fun z => ⟨false,z⟩⟩

def pairId (J : ↥(sub₀)) (i : ↥(localSupport univ J.val)) := i.val.val + t.tick J.val * n

theorem real_ids (J : ↥(sub₀)) :
    Names ((arrangeAll w).2.2 (h.index J)) (pairId J) := by
  have pr (e : ↥(localSupport univ J.val)) : 0 < n := Nat.zero_lt_of_lt e.val.isLt
  have d (e : ↥(localSupport univ J.val)) :
      pairId J e / n = t.tick J.val := by
    simp [pairId,Nat.add_mul_div_right _ _ (pr e),Nat.div_eq_of_lt e.val.isLt]
  have m (e : ↥(localSupport univ J.val)) :
      pairId J e % n = e.val.val := by simp [pairId,Nat.mod_eq_of_lt e.val.isLt]
  have b := (h.ready.grading.chart.birth _ J.property).1
  change Names (preimages (pairMap w) (w.1.1.1 * numberReal w) _) _
  rw [h.number_real,h.ready.grading.chart.height]
  apply named_preimages (v := pairId J)
    (fun i j z => Subtype.ext (Fin.ext (by rw [← m i,← m j,z])))
    (fun e => (Nat.div_lt_iff_lt_mul (pr e)).mp ((d e).trans_lt b))
  intro i u
  have np : 0 < n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt u)
  let e : Fin n := ⟨i%n,Nat.mod_lt i np⟩
  have id : 2*(i%n) = HI.ident (.inl (e,false) : Node n r N) := rfl
  rw [pairMap,h.number_real,id,h.occurrence_eq,← h.on_pair]
  constructor
  · rintro ⟨k,l⟩
    refine ⟨⟨e,l⟩,?_⟩
    change i%n + t.tick J.val*n = i
    rw [k,mul_comm,Nat.mod_add_div]
  · rintro ⟨y,v⟩
    have z : e = y.val := Fin.ext (by rw [← m y,v])
    exact ⟨(d y).symm.trans (by rw [v]),z.symm ▸ y.property⟩

theorem capacity (J : ↥(sub₀)) :
    ((arrangeAll w).2.2 (h.index J)).1 = Static.capacity J.val := by
  simpa only [Static.capacity,Fintype.card_coe] using (h.real_ids J).count

end Ordered

/-! Cubic distance threshold leaves enough time for directory construction even before charging the individual wall tests. -/
section
open Route
variable {B : Type} {δ : ℝ} {c : HI.Simulation F}

theorem enum_le (f : ℕ → Bool) (n : ℕ) : (enumerate f n).1 ≤ n := by
  have q := enumerate_spec f n
  let g := fun i : Fin (enumerate f n).1 =>
    (⟨(enumerate f n).2 i.val,(q.valid _ i.isLt).1⟩ : Fin n)
  have e : Function.Injective g := fun i j b =>
    Fin.ext (q.inject _ i.isLt _ j.isLt (congrArg Fin.val b))
  simpa using Fintype.card_le_of_injective g e

namespace Processor

theorem snapshot_length (c : HI.Simulation F) (i : Tower F) :
    length c i ≤ i.val.2/2 * HI.Capture.extent i.val.1 :=
  enum_le _ _

theorem directory (c : HI.Simulation F) (i : Tower F) :
    DirBudget (snapshot c i) (5*amount i.val.1) := by
  let z := i.val.1
  let a := i.val.2/2
  have h := i.property
  have l : HI.Capture.extent z ≤ 5*spanSize z.1 := by
    have t : 0 < z.1.rows := h.pos
    unfold HI.Capture.extent HI.reserve HI.span spanSize; omega
  have p : a+1 ≤ z.1.rows := brief h
  have q : a*(a+1) ≤ z.1.rows := by
    apply le_trans _ h.square
    change a*(a+1) ≤ (a+1)^2
    nlinarith
  obtain ⟨t,ds,x,y,e⟩ := hit h
  obtain ⟨f⟩ := chronological c h e
  unfold amount
  constructor
  · exact_mod_cast (calc
      length c i * (a+1) ≤ a*HI.Capture.extent z*(a+1) :=
        Nat.mul_le_mul_right _ (snapshot_length c i)
      _ = a*(a+1)*HI.Capture.extent z := by ring
      _ ≤ z.1.rows * (5*spanSize z.1) := Nat.mul_le_mul q l
      _ = 5*(z.1.rows*spanSize z.1) := by ring)
  · exact_mod_cast ((Nat.mul_le_mul l p).trans_eq
      (by ring : 5*spanSize z.1*z.1.rows = 5*(z.1.rows*spanSize z.1)))
  · have m : numberReal (snapshot c i) = z.1.pairs := f.number_real
    rw [m]
    exact_mod_cast ((Nat.mul_le_mul (Nat.le_of_succ_le p)
        (show z.1.pairs ≤ spanSize z.1 by unfold spanSize;omega)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 5)))

theorem paid_directory (c : HI.Simulation F) (δ : ℝ) :
    Paid F (snapshot c) (fun i => arrangeAll (snapshot c i)) (Bands.charge δ) := by
  let U := fun i : Tower F => 5*amount i.val.1
  have b : Budget U := by
    intro i
    have p := i.property.pos
    unfold U amount
    exact_mod_cast (show 1 ≤ 5*(i.val.1.1.rows*spanSize i.val.1.1) by
      have : 0 < spanSize i.val.1.1 := by unfold spanSize;omega
      exact Nat.succ_le_of_lt (by positivity))
  apply (paid_arrangeAll (snapshot c) b (directory c)).grow 5
  intro i
  simpa only [U,Nat.cast_ofNat] using mul_le_mul_of_nonneg_left
    ((load_le i.val.1).trans (load_budget δ i)) (by norm_num : (0:ℝ) ≤ 5)

end Processor

end

/-! Two entries at numeric addresses stand for linear functionals evaluated on the true physical coordinates. The interface works even when the two addresses coincide. -/
section

def serial (x : Address) := 2*x.2 + parity x
def numAt (x : (Λ)) := serial (coord HI.ident x)
def line (x : Sparse F) : Ratio.Line F :=
  ((serial x.1.1,x.1.2),serial x.2.1,x.2.2)

theorem serial_inj : Function.Injective serial := by
  rintro ⟨(_|_),i⟩ ⟨(_|_),j⟩ <;> simp [serial,parity] <;> omega

theorem numAt_inj : Function.Injective (numAt (n := n) (r := r) (N := N)) := by
  apply serial_inj.comp
  rintro (x|x) (y|y) <;> simp [coord,HI.ident_inj.eq_iff]

theorem fixed_serial {b : X → Address} (h : Fixed F b) :
    Fixed F (fun i => serial (b i)) :=
  ((Fixed.num 2).times h.snd).inc h.fst.ofBool

theorem fixed_line : Fixed F (line (F := F)) := by
  let z := Fixed.var (F := F) (X := Sparse F)
  exact ((fixed_serial z.fst.fst).pair z.fst.snd).pair
    ((fixed_serial z.snd.fst).pair z.snd.snd)

variable {V : Type}

omit [DecidableEq F] in
theorem scalar (w : (Λ) → F) (β : ((Λ) → F) →ₗ[F] F) :
    β w = ∑ i, w i * β (Pi.single i 1) := by
  have h : w = ∑ i, w i • (Pi.single i (1:F) : (Λ) → F) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => lhs;rw [h]
  simp [map_sum]

omit [DecidableEq F] in
theorem dual {l : List V} {c : V → Sparse F} {v : V → (Λ) → F}
    (h : ∀ x ∈ l, Codes s Z t a (c x) (v x)) :
    Ratio.Dual (fun x => line (c x)) v l := by
  constructor
  · intro β
    let g := fun i : (Λ) => β (Pi.single i 1)
    let f := Reel.encode numAt 0 g
    refine ⟨f,fun x m => ?_⟩
    rw [scalar]
    exact ((h x m) (f ∘ serial) g (fun i _ => Reel.lookup numAt_inj 0 g i)).symm
  · intro f
    let b : ((Λ) → F) →ₗ[F] F :=
      { toFun := fun z => ∑ i, z i * f (numAt i)
        map_add' := by intro x y; simp [add_mul,Finset.sum_add_distrib]
        map_smul' := by intro c x; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum,mul_assoc] }
    exact ⟨b,fun x m => ((h x m) (f ∘ serial) (f ∘ numAt) (fun _ _ => rfl)).symm⟩

end

/-! The numerical combination of two records first sums all contributions at each address. Testing for cancellation here is essential in all characteristics. -/
section

abbrev Mixture (F : Type) := (F × Sparse F) × F × Sparse F
namespace Mixture
variable (b : Mixture F)

def applyTo (f : Address → F) := b.1.1 * sample b.1.2 f + b.2.1 * sample b.2.2 f
def spot (x : Address) := b.applyTo fun i => if serial i = serial x then 1 else 0
def options : List Address := [b.1.2.1.1,b.1.2.2.1,b.2.2.1.1,b.2.2.2.1]

def choose (p : Address → Bool) : List Address → Point F
  | [] => ((false,0),0)
  | x::l => if p x && !decide (b.spot x = 0) then (x,b.spot x) else choose p l

def first := b.choose (fun _ => true) b.options
def second := b.choose (fun i => !decide (serial i = serial b.first.1)) b.options
def combine : Sparse F := (b.first,b.second)

variable {b}
omit [DecidableEq F] in
theorem mem {x : Address} (h : b.spot x ≠ 0) : x ∈ b.options := by
  by_contra he
  simp only [options,List.mem_cons,List.not_mem_nil,or_false,not_or] at he
  apply h
  simp [spot,applyTo,sample,serial_inj.eq_iff,Ne.symm he.1,Ne.symm he.2.1,
    Ne.symm he.2.2.1,Ne.symm he.2.2.2]

theorem result (p : Address → Bool) (l : List Address) :
    (b.choose p l).2 = 0 ∧ (∀ x ∈ l, p x = true → b.spot x = 0) ∨
    (b.choose p l).2 ≠ 0 ∧ p (b.choose p l).1 = true ∧
      b.spot (b.choose p l).1 = (b.choose p l).2 := by
  induction l with
  | nil => simp [choose]
  | cons x l ih =>
    rw [choose]
    split
    · rename_i h
      simp at h
      exact Or.inr ⟨h.2,h.1,rfl⟩
    · rename_i h
      simp at h
      rcases ih with ⟨e,m⟩|q
      · exact Or.inl ⟨e,by simp only [List.mem_cons]; rintro y (rfl|u);exact h;exact m _ u⟩
      · exact Or.inr q

theorem first_ok :
    (b.first.2 = 0 ∧ ∀ x, b.spot x = 0) ∨
    b.first.2 ≠ 0 ∧ b.spot b.first.1 = b.first.2 := by
  rcases result (b := b) (fun _ => true) b.options with ⟨e,u⟩|⟨e,_,u⟩
  · left;refine ⟨e,fun x => ?_⟩
    by_contra h
    exact h (u x (mem h) rfl)
  · exact Or.inr ⟨e,u⟩

theorem second_ok :
    (b.second.2 = 0 ∧ ∀ x, x ≠ b.first.1 → b.spot x = 0) ∨
    b.second.2 ≠ 0 ∧ b.second.1 ≠ b.first.1 ∧ b.spot b.second.1 = b.second.2 := by
  rcases result (b := b) (fun i => !decide (serial i = serial b.first.1)) b.options with
    ⟨e,u⟩|⟨e,v,u⟩
  · left;refine ⟨e,fun x h => ?_⟩
    by_contra he
    exact he (u x (mem he) (by simp [serial_inj.eq_iff,h]))
  · exact Or.inr ⟨e,by simpa [second,serial_inj.eq_iff] using v,u⟩

end Mixture

end

end NR53.Ladder.Wall
