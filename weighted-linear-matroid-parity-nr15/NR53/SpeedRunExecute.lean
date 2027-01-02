import NR53.SpeedCutsCount

/-! The order for an unchanged interval has an empty write range. Every other nontrivial interval keeps all active flags unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Segments
open Finset Classical Phys.Uncut.Timeline.Track
variable {n i j k d t m : ℕ} {f g : Mem ℤ} {p q : ℤ × ℤ} {E : Finset ℕ} {u : Mem ℕ}
open Relay
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {b c : Bool} {a : Plan} {x : Book} {y : Data} {o : Order} {w : Held.Frame F}
  {s : Scan F} {r l : ℕ} {M : Axis}

def order (b : Bool) (f g : Mem ℤ) (i k : ℕ) : Order :=
  ((switchTag (f i) (g i),b,i,if f i = g i then i else k),g i,0,unused)

def command (n : ℕ) (b : Bool) (f g : Mem ℤ) (j : ℕ) :=
  order b (tab 0 n f) (tab 0 n g) (edge n f g j) (edge n f g (j+1))

theorem command_live (b : Bool) (h : j < (cuts n f g).card) :
    command n b f g j = order b f g (edge n f g j) (edge n f g (j+1)) := by
  simp only [command,order,tab_in _ _ (edge_small h)]

theorem kind (b : Bool) (f g : Mem ℤ) (i k : ℕ) :
    tag (order b f g i k) = 0 ∨ tag (order b f g i k) = 1 :=
  point_tag b i (f i) (g i)

theorem equal_rates (e : change f g t = change f g i) (z : f i = g i) : f t = g t := by
  by_contra u
  simp only [change,action,ite_eq_right u,ite_eq_left z,Prod.mk.injEq] at e
  exact u (e.1.trans e.2.symm)

theorem two_rates (e : change f g t = change f g i) (z : f i ≠ g i) :
    f t = f i ∧ g t = g i := by
  have a : f t ≠ g t := by
    intro q
    exact z (equal_rates e.symm q)
  simpa only [change,action,ite_eq_right a,ite_eq_right z,Prod.mk.injEq] using e

structure Run (b : Bool) (f g : Mem ℤ) (i k : ℕ) (o : Order) : Prop where
  kinds : tag o = 0 ∨ tag o = 1
  side : dir o = b
  start : (interval o).1 = i
  stop : (interval o).2 ≤ k
  value : rate o = g i
  cells : ∀ t, i ≤ t → t < k → g t = if t < (interval o).2 then rate o else f t
  held : tag o = 0 → ∀ t, i ≤ t → t < (interval o).2 → (f t = -1 ↔ rate o = -1)
  slot : tag o = 1 → (interval o).2 = i+1 ∧ (rate o = -1 ↔ f i ≠ -1)

theorem command_ok (h : j < (cuts n f g).card) (b : Bool) :
    Run b f g (edge n f g j) (edge n f g (j+1)) (command n b f g j) := by
  rw [command_live b h]
  have u := edge_next h
  refine ⟨kind ..,rfl,rfl,?_,rfl,?_,?_,?_⟩
  · simp only [order,interval]
    split <;> omega
  · intro t l e
    have q := inside h l e
    simp only [order,interval,rate]
    split
    next z => rw [ite_eq_right (not_lt_of_ge l)];exact (equal_rates q z).symm
    next z => exact (two_rates q z).2
  · intro z t l e
    simp only [order,interval,rate] at e ⊢
    split at e
    · omega
    next q =>
      rw [(two_rates (inside h l e) q).1]
      unfold order tag switchTag at z
      dsimp only at z
      split_ifs at z <;> simp_all
  intro z
  change switchTag (f _) (g _) = 1 at z
  have a : f (edge n f g j) ≠ g (edge n f g j) := by
    intro e;rw [e] at z;unfold switchTag at z;split_ifs at z
  have t : g (edge n f g j) = -1 ↔ f (edge n f g j) ≠ -1 := by
    unfold switchTag at z
    split_ifs at z <;> simp_all
  have e : ¬ passive (change f g (edge n f g j)) := by
    rw [change,action,ite_eq_right a,passive]
    exact fun r => r.2 (t.mpr r.1)
  exact ⟨by simp only [order,interval,ite_eq_right a,singleton h e],t⟩

/-! One interval order advances the prefix of the speed cache, leaves prices and the physical time unchanged, and increases the stock by at most its border charge. -/
section

def patch (M : Axis) (b : Bool) (g : Mem ℤ) (i : ℕ) : Axis :=
  fun c j => if c = b ∧ j < i then g j else M c j

theorem patch_nil (M : Axis) (b : Bool) (g : Mem ℤ) : patch M b g 0 = M := by
  funext c j;simp [patch]

namespace Run
variable (z : Run b (M b) g i k o) (q₀ : y.speed = patch M b g i)
include z q₀

theorem cached (l : i ≤ t) : y.speed b t = M b t := by
  rw [q₀,patch,ite_eq_right (fun e => (not_lt_of_ge l) e.2)]

theorem patched (l : i < k) :
    retune y.speed (dir o) (interval o) (rate o) = patch M b g k := by
  funext c j
  rw [z.side,q₀,retune,z.start,patch,patch]
  have h := z.stop
  by_cases e : c = b
  · subst c
    by_cases r : i ≤ j ∧ j < k
    · rw [ite_eq_left (show b = b ∧ j < k from ⟨rfl,r.2⟩),z.cells j r.1 r.2]
      simp only [true_and,r.1,not_lt_of_ge r.1,↓reduceIte]
    simp only [true_and]
    split_ifs <;> omega
  simp [e]

theorem safe (u : k ≤ sources x.1 b) (t : Rate (g i)) (z₀ : tag o = 0) :
    Work x y o := by
  refine ⟨by rw [z.side];exact z.stop.trans u,by rw [z.value];exact t,?_⟩
  change SameActive _ _ (retune y.speed (dir o) (interval o) (rate o))
  rw [z.side]
  apply reuse_ok
  intro j r e
  rw [z.start] at r
  rw [z.cached q₀ r]
  exact z.held z₀ j r e

theorem flip_ok (u : k ≤ sources x.1 b) (l : i < k) (t : Rate (g i)) (z₀ : tag o = 1) :
    Relay.Entry x y o := by
  unfold Relay.Entry axis
  rw [z.side,z.start,z.cached q₀ le_rfl]
  exact ⟨l.trans_le u,by rw [z.value];exact t,(z.slot z₀).2⟩

theorem applies (e : Agree x y) (u : k ≤ sources x.1 b) (l : i < k) (t : Rate (g i))
    (s : Scan F) (w : Held.Frame F) :
    let x' := (serve s x o w).1
    x'.1 = x.1 ∧ x'.2.1 = x.2.1 ∧
    ∃ d, Agree x' d ∧ d.price = y.price ∧ d.left = y.left ∧
      d.speed = patch M b g k ∧ load x.1 d ≤ load x.1 y + border x.1 o := by
  dsimp only
  have h := z.patched q₀ l
  rcases z.kinds with a|a
  · rw [serve,ite_eq_left a]
    exact ⟨rfl,rfl,_,e.swing (z.safe q₀ u t a),rfl,rfl,h,Nat.le_add_right ..⟩
  rw [serve,ite_eq_right (by omega : tag o ≠ 0),ite_eq_left a]
  have v : interval o = (axis o,axis o+1) :=
    Prod.ext rfl (by rw [axis,z.start,(z.slot a).1])
  rw [v] at h
  exact ⟨rfl,rfl,_,e.flip (z.flip_ok q₀ u l t a),rfl,rfl,h,change_load e.size a⟩

end Run

end

/-! Every charged active transition has an original singleton time. The passive interval operations do not start any additional clocks. -/
def breadth (a : Plan) (b : Bool) (f g : Mem ℤ) :=
  ∑ i ∈ Finset.range (sources a b), border a (Relay.point b i (f i) (g i))

def burden (a : Plan) (b : Bool) (f g : Mem ℤ) (j : ℕ) :=
  border a (command (sources a b) b f g j)

def paidBorders (a : Plan) (b : Bool) (f g : Mem ℤ) (t : ℕ) :=
  ∑ j ∈ Finset.range t, burden a b f g j

theorem paidBorders_le (a : Plan) (b : Bool) (f g : Mem ℤ) :
    paidBorders a b f g (cuts (sources a b) f g).card ≤ breadth a b f g := by
  let n := sources a b
  let L := cuts n f g
  let z := edge n f g
  have h : Set.InjOn z ↑(Finset.range L.card) := by
    intro i y j r e
    rcases lt_trichotomy i j with v|v|v
    · exact ((point_strict n v (mem_range.mp r)).ne e).elim
    · exact v
    exact ((point_strict n v (mem_range.mp y)).ne e.symm).elim
  have u : (Finset.range L.card).image z ⊆ Finset.range n := by
    intro i e
    obtain ⟨k,l,rfl⟩ := mem_image.mp e
    exact mem_range.mpr (edge_small (mem_range.mp l))
  have t := sum_le_sum_of_subset (f:=fun i => border a (Relay.point b i (f i) (g i))) u
  rw [sum_image h] at t
  refine le_trans ?_ t
  apply le_of_eq
  apply sum_congr (show Finset.range L.card = Finset.range L.card from rfl)
  intro j g
  rw [burden,command_live b (mem_range.mp g)]
  rfl

def price (a : Plan) (b : Bool) (f g : Mem ℤ) :=
  1 + ((cuts (sources a b) f g).card + breadth a b f g) * tariff a 0

def bill (a : Plan) (b : Bool) (f g : Mem ℤ) (j : ℕ) :=
  (1+burden a b f g j)*tariff a 0

theorem bill_sum (a : Plan) (b : Bool) (f g : Mem ℤ) :
    ∑ j ∈ Finset.range (cuts (sources a b) f g).card, bill a b f g j ≤ price a b f g := by
  unfold bill price
  rw [← sum_mul,sum_add_distrib,sum_const,smul_eq_mul,mul_one,card_range]
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add_left (paidBorders_le ..) _)).trans
    (Nat.le_add_left ..)

/-! The charged execution of a list of orders realizes a progressive update of the cached speeds. A complete side may also have zero slots. -/
abbrev Stream := ℕ × Mem Order

def stream (a : Plan) (b : Bool) (f g : Mem ℤ) : Stream :=
  ((cuts (sources a b) f g).card,command (sources a b) b f g)

def applyTo (s : Scan F) (w : Held.Frame F) (x : Book) (o : Stream) :=
  scan x fun j z => (serve s z (o.2 j) w).1

def finish (s : Scan F) (w : Held.Frame F) (x : Book) (o : Stream) :=
  applyTo s w x o o.1

theorem apply_step (s : Scan F) (w : Held.Frame F) (x : Book) (o : Stream) (j : ℕ) :
    applyTo s w x o (j+1) = (serve s (applyTo s w x o j) (o.2 j) w).1 := rfl

theorem plan_fixed (s : Scan F) (w : Held.Frame F) (x : Book) (o : Stream) (j : ℕ) :
    (applyTo s w x o j).1 = x.1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [apply_step,same_plan,ih]

theorem exec_prefix (e : Agree x y) (v : ∀ i < sources x.1 b, Rate (g i)) (s : Scan F)
    (w : Held.Frame F) (l : j ≤ (stream x.1 b (y.speed b) g).1) :
    let z := applyTo s w x (stream x.1 b (y.speed b) g) j
    z.2.1 = x.2.1 ∧ ∃ d, Agree z d ∧ d.price = y.price ∧ d.left = y.left ∧
      d.speed = patch y.speed b g (edge (sources x.1 b) (y.speed b) g j) ∧
      load x.1 d ≤ load x.1 y + paidBorders x.1 b (y.speed b) g j := by
  induction j with
  | zero =>
    dsimp only
    rw [edge_first,patch_nil]
    exact ⟨rfl,y,e,rfl,rfl,rfl,Nat.le_add_right ..⟩
  | succ j ih =>
    obtain ⟨k,d,u,p,r,z,m⟩ := ih (Nat.le_of_succ_le l)
    have t : j < (cuts (sources x.1 b) (y.speed b) g).card := l
    have a := (command_ok t b).applies z u (by rw [plan_fixed];exact edge_le ..)
      (edge_next t) (v _ (edge_small t)) s w
    dsimp only at a ⊢
    obtain ⟨_,h,d',u',p',r',z',m'⟩ := a
    rw [plan_fixed] at m'
    rw [apply_step]
    refine ⟨h.trans k,d',u',p'.trans p,r'.trans r,z',?_⟩
    rw [paidBorders,sum_range_succ,← Nat.add_assoc]
    exact m'.trans (Nat.add_le_add_right m _)

theorem exec_side (e : Agree x y) (v : ∀ i < sources x.1 b, Rate (g i)) (s : Scan F)
    (w : Held.Frame F) :
    let z := finish s w x (stream x.1 b (y.speed b) g)
    z.1 = x.1 ∧ z.2.1 = x.2.1 ∧ ∃ d, Agree z d ∧ d.price = y.price ∧ d.left = y.left ∧
      d.speed = patch y.speed b g (sources x.1 b) ∧
      load x.1 d ≤ load x.1 y + breadth x.1 b (y.speed b) g := by
  obtain ⟨h,d,u,p,r,z,m⟩ := exec_prefix e v s w le_rfl
  unfold stream at z
  dsimp only at z
  rw [edge_end] at z
  exact ⟨plan_fixed ..,h,d,u,p,r,z,m.trans (Nat.add_le_add_left (paidBorders_le ..) _)⟩

/-! Each iteration reads one supplied command and invokes the charged bank transition on the current book. -/
section
variable {X : I → Book} {W : I → Held.Frame F} {G H : I → Mem ℤ} {B : I → Bool}

abbrev Task (F : Type) := (Book × Stream) × Held.Frame F

def entry (x : Book) (w : Held.Frame F) (b : Bool) (f g : Mem ℤ) : Task F :=
  ((x,stream x.1 b f g),w)

def atJob (s : Scan F) (z : Task F) (j : ℕ) : Relay.Job F :=
  (applyTo s z.2 z.1.1 z.1.2 j,z.1.2.2 j,z.2)

theorem at_plan (s : Scan F) (z : Task F) (j : ℕ) :
    (atJob s z j).1.1 = z.1.1.1 := plan_fixed ..

theorem at_cost (s : Scan F) (w : Held.Frame F) (x : Book) (b : Bool) (f g : Mem ℤ) (j : ℕ) :
    fee s (atJob s (entry x w b f g) j) 0 = (bill x.1 b f g j:ℝ) := by
  let y := atJob s (entry x w b f g) j
  have h : tag y.2.1 ≠ 2 := by
    have q : tag y.2.1 = 0 ∨ tag y.2.1 = 1 := kind .. 
    omega
  rw [fee,used,runCost,ite_eq_right h,Nat.add_zero,at_plan]
  rfl

theorem side_paid (s : Scan F) (B : I → Bool) (G H : I → Mem ℤ)
    (W : I → Held.Frame F) (x : ∀ i, ∃ y, Agree (X i) y) :
    Paid F (fun i => entry (X i) (W i) (B i) (G i) (H i))
      (fun i => finish s (W i) (X i) (stream (X i).1 (B i) (G i) (H i)))
      (fun i => (price (X i).1 (B i) (G i) (H i):ℝ)) := by
  let Z := fun i => entry (X i) (W i) (B i) (G i) (H i)
  let m := fun i => (Z i).1.2.1
  let U := fun i j => fee s (atJob s (Z i) j) 0
  let V := fun i j => applyTo s (W i) (X i) (Z i).1.2 j
  let T := fun i => (price (X i).1 (B i) (G i) (H i):ℝ)
  have t : Budget T := Budget.of_nat (fun i => Nat.add_pos_left Nat.one_pos _)
  have a (i) : ∑ j ∈ Finset.range (m i), U i j ≤ (↑(1:ℕ):ℝ)*T i := by
    simp only [U,Z,at_cost,Nat.cast_one,one_mul,← Nat.cast_sum]
    exact Nat.cast_le.mpr (bill_sum ..)
  apply Paid.amortized (n:=m) (s:=V) (U:=U) t (fun _ _ _ => fee_one ..) 1 a
    Paid.input.fst.snd.fst Paid.input.fst.fst
  let Y := fun i : Tick m => ((Z i.1,i.2.val),V i.1 i.2.val)
  let J := fun i : Tick m => atJob s (Z i.1) i.2.val
  have f := Fixed.var (F:=F) (X:=(Task F × ℕ) × Book)
  have q : Paid F Y J (fun i => U i.1 i.2.val) :=
    (f.snd.pair ((f.fst.fst.fst.snd.snd.get f.fst.snd).pair f.fst.fst.snd)).paid Y
      (fun i => fee_one ..)
  have r (i : Tick m) : (J i).1.1 = (X i.1).1 := at_plan ..
  have u (i : Tick m) : Sized (J i).1.1 := by rw [r];exact (x i.1).choose_spec.size
  have v (i : Tick m) : Fits (J i).1.1 (tariff (J i).1.1 0:ℝ) := by
    rw [r];exact (x i.1).choose_spec.fits
  exact q.seq (serve_paid (a₁:=J) (w₁:=fun _ => 0) s u v).fst

/-! The second side uses the output book of the first. Both sides together preserve the time and produce an agreeing cache of the desired rates. -/
section
variable {V : Axis} {Q L : I → Axis}

abbrev Batch (F : Type) := Task F × Stream

def input (x : Book) (w : Held.Frame F) (M V : Axis) : Batch F :=
  (entry x w true (M true) (V true),stream x.1 false (M false) (V false))

def first (s : Scan F) (w : Held.Frame F) (x : Book) (M V : Axis) :=
  finish s w x (stream x.1 true (M true) (V true))

def adjustBoth (s : Scan F) (w : Held.Frame F) (x : Book) (M V : Axis) :=
  finish s w (first s w x M V) (stream x.1 false (M false) (V false))

def bothBorders (a : Plan) (M V : Axis) :=
  breadth a true (M true) (V true) + breadth a false (M false) (V false)

def spend (a : Plan) (M V : Axis) :=
  price a true (M true) (V true) + price a false (M false) (V false)

theorem first_plan (s : Scan F) (w : Held.Frame F) (x : Book) (M V : Axis) :
    (first s w x M V).1 = x.1 := plan_fixed ..

theorem change_both (e : Agree x y) (v : Speeds x.1 V) (s : Scan F) (w : Held.Frame F) :
    let z := adjustBoth s w x y.speed V
    z.1 = x.1 ∧ z.2.1 = x.2.1 ∧ ∃ d, Agree z d ∧ d.price = y.price ∧ d.left = y.left ∧
      d.speed = V ∧ load x.1 d ≤ load x.1 y + bothBorders x.1 y.speed V := by
  let r := first s w x y.speed V
  obtain ⟨_,b,d,u,p,l,z,g⟩ := exec_side e (v true) s w
  change Agree r d at u
  have a : r.1 = x.1 := first_plan ..
  have c : d.speed false = y.speed false := by rw [z];funext i;simp [patch]
  have k (i) (h : i < sources r.1 false) : Rate (V false i) :=
    v false i (by rwa [a] at h)
  have q := exec_side u k s w
  dsimp only at q ⊢
  rw [a,c] at q
  obtain ⟨s₁,s₂,h,y₁,e₁,f₁,g₁,u₁⟩ := q
  have known : Same x.1 h.speed V := by
    rw [g₁,z]
    intro t i h
    cases t <;> simp [patch,h]
  change (adjustBoth s w x y.speed V).1 = x.1 at s₁
  have y₂ : Agree (adjustBoth s w x y.speed V) {h with speed:=V} :=
    ⟨y₁.size,y₁.small,y₁.fit,y₁.margin,y₁.top,y₁.both,visible y₁.synced (fun _ _ _ => rfl)
      (by rw [s₁];exact known)⟩
  refine ⟨s₁,s₂.trans b,_,y₂,e₁.trans p,f₁.trans l,rfl,?_⟩
  rw [bothBorders,← Nat.add_assoc]
  exact u₁.trans (Nat.add_le_add_right g _)

/-! Sequential execution of the two charged loops with a common input and no access to the reference speeds. -/
theorem paid_both (s : Scan F) (Q L : I → Axis) (W : I → Held.Frame F)
    (h : ∀ i, ∃ y, Agree (X i) y ∧ y.speed = Q i) (v : ∀ i, Speeds (X i).1 (L i)) :
    Paid F (fun i => input (X i) (W i) (Q i) (L i))
      (fun i => adjustBoth s (W i) (X i) (Q i) (L i))
      (fun i => (spend (X i).1 (Q i) (L i):ℝ)) := by
  let Z := fun i => first s (W i) (X i) (Q i) (L i)
  let T := fun i => (spend (X i).1 (Q i) (L i):ℝ)
  let A := fun i => input (X i) (W i) (Q i) (L i)
  have u (i) : ∃ y, Agree (Z i) y := by
    obtain ⟨y,e,q⟩ := h i
    obtain ⟨_,_,d,p,_⟩ := exec_side e (v i true) s (W i)
    unfold Z first
    rw [← q]
    exact ⟨_,p⟩
  have p := Paid.input (a:=A) (F:=F) (T:=T)
  have r : Paid F A Z T :=
    p.fst.seq ((side_paid s (fun _ => true) (fun i => Q i true) (fun i => L i true) W
      (fun i => ⟨_,(h i).choose_spec.1⟩)).mono (fun i => Nat.cast_le.mpr (Nat.le_add_right ..)))
  have f := side_paid s (fun _ => false) (fun i => Q i false) (fun i => L i false) W u
  have b (i) : (Z i).1 = (X i).1 := first_plan ..
  have y := f.mono (U:=T) (fun i => by rw [b];exact Nat.cast_le.mpr (Nat.le_add_left ..))
  have a := ((r.pair p.snd).pair p.fst.snd).congr (f:=fun i =>
    entry (Z i) (W i) false (Q i false) (L i false)) (by
      intro i;unfold entry;rw [b];rfl)
  exact a.seq (y.congr (fun i => by rw [b];rfl))

end

end

end NR53.Alarm.Segments
