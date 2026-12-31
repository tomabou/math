import NR53.TieLabGroupRun
import NR53.TieLabSpanRoute
import NR53.RepairNarrow

/-! After a completed movement, the restored book satisfies the induction invariant for the next coarser partition, on every axis of the local problem. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual
section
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
open Branched Branched.Refill
variable {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {a : ℕ} {labels : Mem ℕ} {fees : Mem ℤ} {bks : Mem (Grid F)}
  {y : Refill.File F} {γ : Spin.Structure (Fin n)}
  {g : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
variable {Y : Type} {q : Fin n → Y} {L : ℕ} {c : Mem F}
variable {i j k : Fin n} {r₀ : Fin n → Y}
open Phys.Reader.Collect.ByOwner
variable {base : Mem ℕ} {grid : Grid F}

section

def record (z : Cabinet F) := Collect.extract (Roll.layer z)

def Outbook (τ : Reprice.Task X n) (r₀ : Fin n → Y) (a : ℕ)
    (K : Matrix (Fin n) (Fin n) F) (W : (Fin n → F) →ₗ[F] (Fin n → F))
    (P : Fin n → ℤ) (color : Fin n → Bool) (z : Cabinet F) :=
  ∃ β D M, ChildrenAt τ r₀ a (record z) β K D M W
    (leafPrice n z) (evalAt n z.1.1.1.2) P color

theorem shade_of_paint (e : Front.paint n z.1.1 = tones n a) : shade n z = rowBits n a := by
  funext i
  have h := congrFun e i
  change (if shade n z i then (1:ℤ) else -1) = (if rowBits n a i then 1 else -1) at h
  cases u : shade n z i <;> cases w : rowBits n a i <;> simp [u,w] at h ⊢

namespace ChildrenAt
variable (e : ChildrenAt τ q a κ β K D M W π p P color)
  (h : Formation q s P d times color f K) (w : Joining q r₀ s K f)
include e w

theorem previous_local : LocalMap r₀ (chainMap s f W) := by
  obtain ⟨_,u⟩ := e.book
  have g := (u.map_local (q:=r₀) (fun i j v => w.merge i j (e.sub i j v))).1
  exact local_chain (e.link.local g (w.children e.split)) w.column

include h

set_option maxHeartbeats 900000 in
theorem finish (b : Begun τ s P d K f color z W)
    (stable : StableGroups r₀ (conclude z))
    (roots : ∀ i j, Recording.label τ i = Recording.label τ j → r₀ i = r₀ j)
    (b₀ : Front.paint n z.1.1 = tones n a) :
    Outbook τ r₀ a (afterTable s K f) (chainMap s f W) (outerPrices s P d (leftTime z)) color
      (Uncut.thin (conclude z)) := by
  let y := Uncut.thin (conclude z)
  have r := b.completed h.joined
  obtain ⟨γ,G,N,v,l,unit,pal,prices⟩ := r.issued
  have g := v.contained (b.grouped h.joined stable) roots
  have eq : Front.paint n y.1.1 = tones n a := r.same.trans b₀
  have m := v.map_local g
  have t := l.recover m.1 m.2 (e.previous_local w)
  refine ⟨γ,exiting G s f,N,e.rows,r.toll,?_,g,t,unit,prices,?_,l,Uncut.change K W,?_⟩
  · exact e.signs
  · rwa [← shade_of_paint eq]
  rw [block_id (internal_transport t w.after),afterTable,← h.joined.restore_full G,repaired_exact]
  rw [← eq]
  exact v

end ChildrenAt

end

/-! Read the charges of the local invocation directly from the incoming and outgoing postorder arrays. -/
section

theorem local_span (size : y.width = n) (i : Fin n) :
    Repair.length (piles n (localInput y c α L) i) = spanAt y.tape i.val :=
  Restart.BySpan.tower_spanAt (y,default,fun _ => 0) (i.isLt.trans_eq size.symm)

open Phys.Reader.Collect Roll

set_option maxHeartbeats 750000 in
theorem returned_span (a : Stacked A z P₀)
    (m : Uncut J root (piles n z) (Wedge.home A) B.B C M)
    (t : ∀ i, TrueDepth (piles n z i)) (k : Fin n) :
    spanAt (record (Uncut.thin z)) k.val ≤ Repair.length (piles n (Uncut.thin z) k) := by
  let p := evalAt n z.1.1.1.2
  let s := Front.paint n z.1.1
  let h := piles n z
  let f := Wedge.home A
  let T := fun k => P₀ (A.ofAxis k)
  have report : Roll.Shows (Roll.layer z) s p h f := by
    refine ⟨a.root.data.length,?_,a.root.data.hub,fun _ => rfl,fun _ => Pile.Same.refl _⟩
    intro i
    simp [s,Front.paint,side,small,Roll.layer]
    rfl
  have shelves (k) (u : k ∈ centers f Set.univ) : Shelf s p h k (part f k) (T k) := by
    rw [segment _ u.2]
    have r := a.saved (A.ofAxis k)
    rw [show A.hub (A.ofAxis k) = k from u.2] at r
    exact r
  have c : record (Uncut.thin z) = Collect.extract (Roll.layer z) :=
    Collect.Splitter.strip_extract (Roll.layer z)
  rw [c]
  exact span_full m.chart t report shelves k

def Burden (κ : Replace.Packet F) (π : Fin n → ℤ) (z : Cabinet F) (time : Fin n → ℤ) :=
  ∀ i : Fin n, |leafPrice n z i - π i| + (spanAt (record z) i.val:ℤ) ≤
    spanAt κ i.val + time i

theorem Begun.burden (b : Begun τ s P d K f color (localInput y c α L) W)
    (h : Joined s P d times color f K) (size : y.width = n) (price : leafPrice n (localInput y c α L) = π) :
    Burden y.tape π (Uncut.thin (conclude (localInput y c α L))) (fun i => (L:ℤ)-d i) := by
  have a₁ := b.completed h
  obtain ⟨_,_,_,_,_,_,_,_,_,a,w,l,e⟩ := b.ready
  have g := Front.walk a.ready
  obtain ⟨_,_,u⟩ := arrive a h g w l e
  obtain ⟨_,_,_,_,_,_,_,s₁,_,x⟩ := u.reached
  have r : History τ (Uncut.change (adjusted s d K f) W)
      (Front.paint n (localInput y c α L).1.1) (localInput y c α L) univ := by
    refine ⟨?_,b.depth,rfl,fun i _ => b.toll i⟩
    rw [(Phys.printed a.ready.root.data).1,(Phys.printed a.ready.root.data).2]
    exact ⟨_,w.chart⟩
  intro i
  have t := a₁.charge i
  rw [Spent,local_span size,price] at t
  exact (add_le_add le_rfl (Int.ofNat_le.mpr (returned_span s₁ x (r.advance g).depth i))).trans t

end

/-! Coarsening one terminal block leaves a book for the full current contact table and charges only the removed lengths. -/
section

theorem Outbook.replace (v : Outbook τ q a K W P color z) (e : AgreesOn q K J) :
    Outbook τ q a J W P color z := by
  obtain ⟨β,D,M,b⟩ := v
  exact ⟨β,D,M,b.replace e⟩

structure Result (τ : Reprice.Task X n) (r₀ : Fin n → Y) (a : ℕ)
    (s : Fin n) (P d : Fin n → ℤ) (K D : Matrix (Fin n) (Fin n) F)
    (f : V → Fin n → F) (W : (Fin n → F) →ₗ[F] (Fin n → F)) (color : Fin n → Bool)
    (κ : Replace.Packet F) (π p : Fin n → ℤ) (labels : Mem ℕ) (fees : Mem ℤ)
    (c : Mem F) (L : ℕ) (z : Cabinet F) : Prop where
  input : Uncut.thin z = localInput (emptyPage n a labels fees κ) c (P s) L
  price : evalAt n z.1.1.1.2 = p
  next : Outbook τ r₀ a (afterTable s K f) (chainMap s f W) (outerPrices s P d L) color
    (Uncut.thin (conclude z))
  charge : Burden κ π (Uncut.thin (conclude z)) (fun i => (L:ℤ)-d i)
  prepare : ∀ (grid : Grid F) (base : Mem ℕ), 0 < L →
    Uncut.Depicts a (transport D (adjusted s d K f)) (D *ᵥ center s f) grid →
    Restitch.Numbered (emptyPage n a labels fees κ) n base →
    Uncut.Extra.Prepared n z (grid,base)

namespace ChildrenAt
variable (e : ChildrenAt τ q a κ β K D M W π p P color)
  (h : Formation q s P d times color f K) (w : Joining q r₀ s K f)
include e h w

set_option maxHeartbeats 1400000 in
theorem advance (lab : ∀ i, labels i.val = (Recording.label τ i).val)
    (prices : ∀ i, π i = fees i.val)
    (src : ∀ i : Fin n, c i.val = (D *ᵥ center s f) i)
    (lim : ∀ i, d i ≤ (L:ℤ)) :
    ∃ bks, Result τ r₀ a s P d K D f W color κ π p labels fees c L
      (localInput (page n a labels fees κ bks) c (P s) L) := by
  have b := e.corrected h
  obtain ⟨T,A₀,H₀,k,v,l,o,_,u⟩ := b.saved
  obtain ⟨γ,T',g,G₀,t,j⟩ := read_page k b.size o b.pairs e.toll lab prices
  let y := page n a labels fees κ (memo n a κ (forestForm H₀ A₀))
  have m : PageProof y τ false β T A₀ H₀ (Uncut.change (adjusted s d K f) W)
      (transport D (adjusted s d K f)) π p g G₀ := by
    refine ⟨rfl,e.rows,b.full,k.taped.built,o,l,read_memo (k.routes b.size o).2,u,?_,γ,T',t,?_⟩
    · rw [v,e.link.change]
    rw [u] at j
    exact j
  have init := e.activate h m v rfl src lim
  obtain ⟨stable,roots⟩ := e.preserve h w m rfl src L
  refine ⟨memo n a κ (forestForm H₀ A₀),skim_input _ _ _ _ _ _ _ _ _,m.price_eq _ _ _,
    e.finish h w init stable roots (local_paint _ _ _ _ _),
    init.burden h.joined m.size (m.leaf_eq _ _ _),?_⟩
  intro grid base pos view num
  have d₀ : Restitch.Numbered y n base := numbered_blocks num
  obtain ⟨order,beg⟩ := m.ranking lab d₀ prices (open_memo k b.size o) b.size b.pairs c (P s) L
  exact e.prepare h m rfl src view pos d₀ order beg

end ChildrenAt

end

/-! The full table is restricted only for the current isolated invocation. The other entries remain available for all ancestors. -/
theorem only_children (q : Fin n → Y) (K : Matrix (Fin n) (Fin n) F) :
    Internal q (onChildren q K) := by
  intro i j a
  by_contra h
  exact a (onChildren_diff h)

theorem only_inside (m : ∀ i j, q i = q j → r₀ i = r₀ j) :
    AgreesOn q K (onChildren r₀ K) :=
  fun _ _ t => (onChildren_same (m _ _ t)).symm

theorem result_agrees (u : Confines r₀ s (center s f)) :
    AgreesOn r₀ (afterTable s (onChildren r₀ K) f) (afterTable s K f) :=
  AgreesOn.transport (fun _ _ v => onChildren_same v)
    (internal_inverse (internal_change _ u))

theorem ChildrenAt.isolate (e : ChildrenAt τ q a κ β K D M W π p P color)
    (h : Formation q s P d times color f (onChildren r₀ K))
    (m : ∀ i j, q i = q j → r₀ i = r₀ j) (u : Confines r₀ s (center s f))
    (lab : ∀ i, labels i.val = (Recording.label τ i).val)
    (prices : ∀ i, π i = fees i.val)
    (src : ∀ i : Fin n, c i.val = (D *ᵥ center s f) i)
    (lim : ∀ i, d i ≤ (L:ℤ)) :
    ∃ bks, let z := localInput (page n a labels fees κ bks) c (P s) L
      Result τ r₀ a s P d (onChildren r₀ K) D f W color κ π p labels fees c L z ∧
      Outbook τ r₀ a (afterTable s K f) (chainMap s f W) (outerPrices s P d L) color
        (Uncut.thin (conclude z)) := by
  obtain ⟨bks,v⟩ := (e.replace (only_inside m)).advance h ⟨m,only_children _ _,u⟩ lab prices src lim
  exact ⟨_,v,v.next.replace (result_agrees u)⟩

end

/-! Time-indexed interpretation of the old postorder. A step changes just the active class, using its actual pivot, offsets and duration. -/
section
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}

section

structure Route (F : Type) [Field F] (n : ℕ) (Y : Type) where
  top : ℕ → Fin n
  zone : ℕ → Set (Fin n)
  dur : ℕ → ℕ
  col : ℕ → Fin n → F
  owner : ℕ → Fin n → Y
  price : ℕ → Fin n → ℤ
  contact : ℕ → Matrix (Fin n) (Fin n) F
  basis : ℕ → (Fin n → F) →ₗ[F] (Fin n → F)

structure Row (u : Route F n Y) (color : Fin n → Bool) (k : ℕ) : Prop where
  positive : 0 < u.dur k
  held : u.top k ∈ u.zone k
  closed : ∀ i j, u.owner k i = u.owner k j → i ∈ u.zone k → j ∈ u.zone k
  off : u.col k (u.top k) = 0
  support : ∀ i, u.col k i ≠ 0 → i ∈ u.zone k ∧ color i = color (u.top k) ∧
    u.price k (u.top k) ≤ u.price k i
  alt : Alt (u.contact k)
  sides : ∀ i j, u.contact k i j ≠ 0 → color i ≠ color j
  feasible : ∀ i ∈ u.zone k, ∀ j ∈ u.zone k, u.owner k i ≠ u.owner k j →
    u.contact k i j ≠ 0 → 0 ≤ u.price k i + u.price k j
  join : ∀ i j, u.owner (k+1) i = u.owner (k+1) j ↔
    u.owner k i = u.owner k j ∨ i ∈ u.zone k ∧ j ∈ u.zone k
  costs : ∀ i, u.price (k+1) i =
    if i ∈ u.zone k then Wedge.stretch (u.price k) (u.top k) (u.dur k) i else u.price k i
  table : u.contact (k+1) = transport (changeAt (u.top k) (u.col k))⁻¹ (u.contact k)
  move : u.basis (k+1) = (Matrix.toLin' (changeAt (u.top k) (u.col k))ᵀ).comp (u.basis k)

def HalfOpen (u : Route F n Y) (k : ℕ) :=
  ∀ i, u.col k i ≠ 0 → u.price k i - u.price k (u.top k) < 2*(u.dur k:ℤ)

structure Segment (u : Route F n Y) (color : Fin n → Bool) (o b : ℕ) (s : Fin n) : Prop where
  positive : 0 < b
  rows : ∀ k < b, Row u color (o+k)
  same : ∀ k < b, u.top (o+k) = s

namespace Route
variable (u : Route F n Y)

def duration (o : ℕ) (k : ℕ) := u.dur (o+k)
def now (o : ℕ) (k : ℕ) := elapsedAt (u.duration o) k
def columns (o b : ℕ) (k : Fin b) := u.col (o+k.val)
def times (o b : ℕ) (k : Fin b) := starts (u.duration o) k

def arrivals (o b : ℕ) (i : Fin n) :=
  insert b ((range b).filter (fun k => i ∈ u.zone (o+k)))

def first (o b : ℕ) (i : Fin n) :=
  (u.arrivals o b i).min' (by exact ⟨b,mem_insert_self _ _⟩)

def delay (o b : ℕ) (i : Fin n) := u.now o (u.first o b i)

theorem first_mem (o b : ℕ) (i : Fin n) : u.first o b i ∈ u.arrivals o b i := min'_mem _ _

theorem first_bound (o b : ℕ) (i : Fin n) : u.first o b i ≤ b := min'_le _ _ (mem_insert_self _ _)

theorem first_in {o b : ℕ} {i : Fin n} (h : u.first o b i < b) :
    i ∈ u.zone (o+u.first o b i) :=
  (mem_filter.mp ((mem_insert.mp (u.first_mem _ _ _)).resolve_left h.ne)).2

theorem first_le {o b k : ℕ} {i : Fin n} (h : k < b) (a : i ∈ u.zone (o+k)) :
    u.first o b i ≤ k :=
  min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr h,a⟩))

theorem now_mono (o : ℕ) : Monotone (u.now o) := elapsedAt_mono _

theorem now_next (o k : ℕ) : u.now o (k+1) = u.now o k + u.dur (o+k) :=
  elapsedAt_succ _ _

@[simp] theorem now_zero (o : ℕ) : u.now o 0 = 0 := by simp [now,elapsedAt]

theorem now_nonneg (o k : ℕ) : 0 ≤ u.now o k := elapsedAt_nonneg _ _

theorem delay_le (o b : ℕ) (i : Fin n) : u.delay o b i ≤ u.now o b :=
  u.now_mono _ (u.first_bound _ _ _)

end Route

end

/-! Along a run of equal pivots the active sets grow. Each old owner has a unique first appearance, with the terminal time reserved for untouched components. -/
section
variable {u : Route F n Y}
namespace Segment
variable (h : Segment u color o b s)

section

include h

theorem holding (v : k < b) : s ∈ u.zone (o+k) :=
  h.same k v ▸ (h.rows k v).held

theorem nested (e : k ≤ m) (v : m < b) : u.zone (o+k) ⊆ u.zone (o+m) := by
  induction e with
  | refl => exact Set.Subset.rfl
  | @step m e ih =>
    intro i t
    have g : m < b := Nat.lt_of_succ_lt v
    have z := ((h.rows m g).join s i).mpr (.inr ⟨h.holding g,ih g t⟩)
    exact (h.rows (m+1) v).closed _ _ z (h.holding v)

theorem in_zone (e : k < b) :
    i ∈ u.zone (o+k) ↔ u.first o b i ≤ k :=
  ⟨u.first_le e,fun z => h.nested z e (u.first_in (lt_of_le_of_lt z e))⟩

theorem root_first : u.first o b s = 0 :=
  Nat.eq_zero_of_le_zero (u.first_le h.positive (h.holding h.positive))

theorem root_zero : u.delay o b s = 0 := by rw [Route.delay,h.root_first,u.now_zero]

theorem together (t : u.owner o i = u.owner o j) (e : k ≤ b) :
    u.owner (o+k) i = u.owner (o+k) j := by
  induction k with
  | zero => exact t
  | succ k ih =>
    exact ((h.rows k e).join i j).mpr (.inl (ih (by omega)))

theorem prior (t : u.owner o i = u.owner o j) : u.first o b j ≤ u.first o b i := by
  by_cases e : u.first o b i < b
  · exact u.first_le e ((h.rows _ e).closed _ _ (h.together t e.le) (u.first_in e))
  exact (u.first_bound _ _ _).trans (le_of_not_gt e)

theorem same_time (t : u.owner o i = u.owner o j) : u.delay o b i = u.delay o b j :=
  congrArg (u.now o) (le_antisymm (h.prior t.symm) (h.prior t))

theorem class_iff (e : k ≤ b) :
    u.owner (o+k) i = u.owner (o+k) j ↔
      u.owner o i = u.owner o j ∨ u.first o b i < k ∧ u.first o b j < k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,(h.rows k e).join,ih (by omega),h.in_zone e,h.in_zone e]
    constructor
    · rintro ((t|t)|t)
      · exact .inl t
      · exact .inr ⟨Nat.lt_succ_of_lt t.1,Nat.lt_succ_of_lt t.2⟩
      exact .inr ⟨Nat.lt_succ_of_le t.1,Nat.lt_succ_of_le t.2⟩
    rintro (t|t)
    · exact .inl (.inl t)
    exact .inr ⟨Nat.le_of_lt_succ t.1,Nat.le_of_lt_succ t.2⟩

theorem strict (v : k < m) (e : m ≤ b) : u.now o k < u.now o m := by
  have g := (h.rows k (v.trans_le e)).positive
  apply lt_of_lt_of_le _ (u.now_mono o v)
  rw [u.now_next]
  omega

end

/-! Closed forms for all prices in a run, including components that participate only in a later join. -/
section

include h

theorem before_arrival (w : k ≤ u.first o b i) : u.price (o+k) i = u.price o i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : k < b := lt_of_lt_of_le w (u.first_bound _ _ _)
    rw [Nat.add_succ,(h.rows _ e).costs,ite_eq_right (mt (h.in_zone e).mp (by omega))]
    exact ih (by omega)

theorem after_arrival (e : k ≤ b) (w : u.first o b i ≤ k) :
    u.price (o+k) i = outerPrices s (u.price o) (u.delay o b) (u.now o k) i := by
  induction k with
  | zero =>
    have r : u.first o b i = 0 := by omega
    by_cases e : i = s <;> simp [outerPrices,Route.delay,r,e]
  | succ k ih =>
    by_cases v : u.first o b i ≤ k
    · have g : k < b := e
      rw [Nat.add_succ,(h.rows _ g).costs,ite_eq_left ((h.in_zone g).mpr v),h.same _ g,
        Wedge.stretch,ih g.le v,u.now_next]
      by_cases r : s = i
      · subst i;simp [outerPrices,add_assoc]
      simp only [outerPrices,r,Ne.symm r,↓reduceIte];omega
    have r : u.first o b i = k+1 := by omega
    have d : i ≠ s := by intro t;subst i;rw [h.root_first] at r;omega
    rw [h.before_arrival r.ge,outerPrices,ite_eq_right d,Route.delay,r,sub_self,sub_zero]

theorem price :
    u.price (o+b) = outerPrices s (u.price o) (u.delay o b) (u.now o b) :=
  funext fun i => h.after_arrival le_rfl (u.first_bound _ _ i)

theorem pivot_cost (e : k ≤ b) :
    u.price (o+k) s = outerPrices s (u.price o) (u.delay o b) (u.now o k) s :=
  h.after_arrival e (by rw [h.root_first];omega)

theorem eligible (k : Fin b) {i} (v : u.columns o b k i ≠ 0) :
    color i = color s ∧ u.delay o b i ≤ u.times o b k ∧
    outerPrices s (u.price o) (u.delay o b) (u.times o b k) s ≤
      outerPrices s (u.price o) (u.delay o b) (u.times o b k) i := by
  obtain ⟨x,y,z⟩ := (h.rows _ k.isLt).support _ v
  have t := (h.in_zone k.isLt).mp x
  rw [h.same _ k.isLt,h.pivot_cost k.isLt.le,h.after_arrival k.isLt.le t] at z
  exact ⟨y.trans (congrArg color (h.same _ k.isLt)),u.now_mono _ t,z⟩

theorem no_pivot (k : Fin b) : u.columns o b k s = 0 := by
  have y := (h.rows _ k.isLt).off
  rw [h.same _ k.isLt] at y
  exact y

theorem confine : Confines (u.owner (o+b)) s (center s (u.columns o b)) := by
  intro i v
  by_cases e : i = s
  · rw [e]
  have j : summed (u.columns o b) i ≠ 0 := by
    simpa [center,Pi.single_eq_of_ne e] using v
  obtain ⟨k,_,t⟩ := exists_ne_zero_of_sum_ne_zero j
  have w := ((h.rows _ k.isLt).support _ t).1
  exact (h.class_iff le_rfl).mpr (.inr
    ⟨lt_of_le_of_lt ((h.in_zone k.isLt).mp w) k.isLt,h.root_first.trans_lt h.positive⟩)

end

end Segment
end

end

end NR53.Repair.Actual
