import NR53.TieLabOldLabels
import NR53.TraceWalk

/-! The old route is determined by the actual input tape, with no choice of intermediate forms or potentials. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

def route (root : Fin n → Fin n) (y : Refill.File F) (H₀ : Form F (Fin n → F)) :
    Route F n (Fin n) where
  top := pin n y.tape
  zone := area n y.tape
  dur := fun k => ((y.tape.2.1.2 k).2.2.2.1).toNat
  col := delta n y.tape
  owner := owner root y.tape
  price := y.price n
  contact := fun k => physical ((Refill.tag y n).motion H₀ k)
  basis := basis n y.tape

inductive Piece (y : Refill.File F) (H₀ : Form F (Fin n → F))
    (color : Fin n → Bool) (r : Bool) (k : ℕ) : Prop where
  | step {L : Set (Fin n)} {π p σ : Fin n → ℤ} {l : ℤ} {s : Fin n} {v : Fin n → F}
      {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {A : Form F (Fin n → F)}
      (known : (Refill.tag y n).Known k L π p σ l s v A₀)
      (eq : ∀ i ∈ L, y.price n k i = p i)
      (sign : ∀ i ∈ L, σ i = Branched.signs color i)
      (one : v s = 1) (pos : 0 < l) (held : s ∈ L) (allow : Allowed p σ s v)
      (legal : Wedge.Legal p σ A) (small : ∀ i ∉ L, v i = 0)
      (range : r = true → ∀ i, v i ≠ 0 → p i - p s < 2*l)
      (read : (Refill.tag y n).Readout ((Refill.tag y n).motion H₀) k L A) :
      Piece y H₀ color r k

theorem pieces
    (z : Routed (Refill.tag y n) ((Refill.tag y n).Readout ((Refill.tag y n).motion H₀))
      r o β π p σ T A₀)
    (f : (Refill.tag y n).Fresh o β.zone)
    (cost : ∀ i ∈ β.zone, π i = y.table.2 i.val)
    (sign : ∀ i ∈ β.zone, σ i = Branched.signs color i)
    (lo : o ≤ k) (hi : k < o+β.nodes) : Piece y H₀ color r k := by
  induction z with
  | void | pair => rw [Spin.Structure.nodes] at hi;omega
  | @merge o γ η _ _ _ _ _ _ _ u _ d x y =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at hi
    rcases lt_or_ge k (o+γ.nodes) with m|m
    · exact x (f.sub Set.subset_union_left) (fun i b => cost i (.inl b))
        (fun i b => sign i (.inl b)) lo m
    exact y (f.next d u.kept.taped.span) (fun i b => cost i (.inr b))
      (fun i b => sign i (.inr b)) m hi
  | @raise o γ _ _ _ _ _ l j v h _ u pos held al legal _ _ small low _ e read x =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|m
    · exact .step e (previous u.kept.taped f cost) sign h pos held al legal small low read
    exact x f cost sign lo m
  | adjust _ _ h u =>
    exact u f (fun i a => (h i a).1.trans (cost i a))
      (fun i a => (h i a).2.2.trans (sign i a)) lo hi

/-! The color law for the full, unmasked table propagates across the inverse shears. -/
def Colored (C : Matrix (Fin n) (Fin n) F) (color : Fin n → Bool) :=
  ∀ i j, C i j ≠ 0 → color i ≠ color j

theorem active {σ : Fin n → ℤ}
    (sign : ∀ i ∈ L, σ i = Branched.signs color i) (one : v s = 1)
    (held : s ∈ L) (allow : Allowed p σ s v) (small : ∀ i ∉ L, v i = 0)
    (i : Fin n) (b : offset s v i ≠ 0) : i ∈ L ∧ color i = color s ∧ p s ≤ p i := by
  have e : i ∈ L := by by_contra u;exact column_active b one (small i u)
  have w := (allow.coeff _ b).2
  rw [sign _ held,sign _ e] at w
  refine ⟨e,?_,(allow.coeff _ b).1⟩
  cases a : color i <;> cases c : color s <;> simp [Branched.signs,a,c] at w ⊢

theorem Colored.inverse (c : Colored (physical H₀) color)
    (same : ∀ i, offset s v i ≠ 0 → color i = color s) (one : v s = 1) :
    Colored (physical (undone H₀ s v one)) color := by
  intro i j b d
  apply b
  change (undone H₀ s v one).val (axis F i) (axis F j) = 0
  rw [undone_entry]
  change physical H₀ i j - offset s v i * physical H₀ s j -
    offset s v j * physical H₀ i s = 0
  have z (i j) (e : color i = color j) : physical H₀ i j = 0 := by
    by_contra a
    exact c i j a e
  have u : offset s v i * physical H₀ s j = 0 := by
    by_cases a : offset s v i = 0
    · rw [a,zero_mul]
    rw [z _ _ ((same i a).symm.trans d),mul_zero]
  have t : offset s v j * physical H₀ i s = 0 := by
    by_cases a : offset s v j = 0
    · rw [a,zero_mul]
    rw [z _ _ (d.trans (same j a)),mul_zero]
  rw [u,t,z i j d,sub_zero,sub_zero]

theorem painted (c : Colored (physical H₀) color) (e : ∀ m < k, Piece y H₀ color r m) :
    Colored (physical ((Refill.tag y n).motion H₀ k)) color := by
  induction k with
  | zero => exact c
  | succ k ih =>
    cases e k (Nat.lt_succ_self _) with
    | step g _ z h _ w u _ t _ _ =>
      rw [((Refill.tag y n).follows_motion H₀).move g h]
      exact (ih (fun _ x => e _ (Nat.lt_succ_of_lt x))).inverse
        (fun i b => (active z h w u t i b).2.1) h

/-! The reconstructed step satisfies each precondition of the chain theorem. Reading a value between distinct labels never picks a masked entry. -/
theorem Piece.row (z : Piece y H₀ color r k)
    (d : ∀ m ≤ k, Domain root y.tape m) (idp : ∀ i, root (root i) = root i)
    (side : Colored (physical ((Refill.tag y n).motion H₀ k)) color) :
    Row (route root y H₀) color k ∧ (r = true → HalfOpen (route root y H₀) k) := by
  cases z with
  | @step L π p σ l s v A₀ A e eq sign one pos held allow legal small low read =>
    let u := route root y H₀
    have t : u.top k = s := known_pin (κ:=y.tape) e
    have x : u.zone k = L := known_area (κ:=y.tape) e
    have v₀ : (u.dur k : ℤ) = l := by
      have q : (y.tape.2.1.2 k).2.2.2.1 = l := e.time
      change (((y.tape.2.1.2 k).2.2.2.1).toNat : ℤ) = l
      rw [q,Int.toNat_of_nonneg pos.le]
    have f : u.col k = offset s v := by
      change offset (u.top k) ((Refill.tag y n).col k) = _
      rw [t,e.row]
    have local₀ (i) (b : u.col k i ≠ 0) : i ∈ L ∧ color i = color s ∧ p s ≤ p i :=
      active sign one held allow small i (by rw [← f];exact b)
    have h (i) (b : i ∈ L) : u.price k i = p i := eq i b
    have a (i j) : u.owner k i = u.owner k j ↔ Connected root y.tape k i j :=
      parts idp (fun _ y => d _ y.le)
    change Row u color k ∧ (r = true → HalfOpen u k)
    refine ⟨⟨?_,(d k le_rfl).pivot,?_,?_,?_,Form.table_alt _ _,side,?_,
      fun _ _ => owner_join idp d,?_,?_,rfl⟩,?_⟩
    · omega
    · exact fun i j g b => (d _ le_rfl).closed _ b _ ((a i j).mp g)
    · rw [t,f];exact column_off one
    · intro i b
      obtain ⟨z,y,g⟩ := local₀ i b
      rw [x,t,h i z,h s held]
      exact ⟨z,y,g⟩
    · rw [x]
      intro i m j w q w₀
      have unseen : ¬ (Refill.tag y n).Seen k i j := fun v => q ((a i j).mpr (.inr v))
      have read₀ := read i m j w
      rw [ite_eq_right unseen] at read₀
      rw [h i m,h j w]
      exact (legal i j (by rw [← read₀];exact w₀)).1
    · intro i
      rw [t,v₀]
      exact updated e i
    · rw [t,f]
      change physical ((Refill.tag y n).motion H₀ (k+1)) = _
      rw [((Refill.tag y n).follows_motion H₀).move e one]
      exact table_step _ one
    intro b i g
    rw [t,h i (local₀ i g).1,h s held,v₀]
    rw [f] at g
    exact low b i (column_active g one)

/-! Each maximal run cut from the stored flag array is a legal route segment, including the half-open bound on clean input. -/
section
open Postorder.Split Contacts.Remap.Runs
variable {cuts : Postorder.Split.Table}

theorem faithful (idp : ∀ i, root (root i) = root i) (b : Binary root)
    (z : Kept (Refill.tag y n).Known r 0 β π p (Branched.signs color) T A₀)
    (t : respects root β) (cost : ∀ i, π i = y.table.2 i.val)
    (size : y.count = β.nodes) (blank : Blank β H₀)
    (c : Colored (physical (forestForm H₀ A₀)) color)
    (blocks : Blocks y.count (fun k => (y.flags k).1) cuts) :
    Schedule (route root y (forestForm H₀ A₀)) color y.count cuts ∧
    (r = true → ∀ k < y.count, HalfOpen (route root y (forestForm H₀ A₀)) k) := by
  have f : (Refill.tag y n).Fresh 0 β.zone := by
    intro i v
    omega
  have d (k) (u : k < y.count) : Domain root y.tape k :=
    domains b z.taped t f (Nat.zero_le _) (by rw [Nat.zero_add,← size];exact u)
  have e := (z.routes size blank).1
  have g (k) (u : k < y.count) : Piece y (forestForm H₀ A₀) color r k :=
    pieces e f (fun i _ => cost i) (fun _ _ => rfl) (Nat.zero_le _)
      (by rw [Nat.zero_add,← size];exact u)
  have w (k) (u : k < y.count) := (g _ u).row (fun _ v => d _ (v.trans_lt u)) idp
    (painted c (fun _ a => g _ (a.trans u)))
  refine ⟨⟨fun _ a => (w _ a).1,?_⟩,fun v _ a => (w _ a).2 v⟩
  apply blocks.rename id
  intro k u
  cases g _ u with
  | step h _ _ _ _ _ _ _ _ _ _ =>
    change (pin n y.tape k).val = (y.flags k).1
    rw [known_pin (κ:=y.tape) h]
    exact h.pin.symm

end

/-! Keeping the unmasked table is exact on every prefix. Pulling it back by the accumulated matrix recovers the raw input, so the terminal table is uniquely determined. -/
theorem accumulated (t : ∀ m < k, Row u color m) (base : u.basis 0 = LinearMap.id) :
    ∃ D : Matrix (Fin n) (Fin n) F, IsUnit D ∧ u.basis k = Matrix.toLin' Dᵀ ∧
      transport D (u.contact k) = u.contact 0 := by
  induction k with
  | zero =>
    refine ⟨1,isUnit_one,?_,transport_one _⟩
    rw [base]
    apply LinearMap.ext
    intro v
    simp
  | succ k ih =>
    obtain ⟨D,a,h,y⟩ := ih (fun _ b => t _ (Nat.lt_succ_of_lt b))
    have x := t k (Nat.lt_succ_self _)
    have g := change_unit x.off
    refine ⟨D * changeAt (u.top k) (u.col k),a.mul g,?_,?_⟩
    · rw [x.move,h]
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply,Matrix.toLin'_apply,Matrix.transpose_mul,Matrix.mulVec_mulVec]
    rw [x.table,transport_comp,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp g),Matrix.mul_one,y]

theorem final_matrix (t : ∀ m < k, Row u color m) (base : u.basis 0 = LinearMap.id)
    (chart : u.contact 0 = Uncut.change C (u.basis k)) : u.contact k = C := by
  obtain ⟨D,a,h,y⟩ := accumulated t base
  have r := y.trans chart
  rw [h,transport_change] at r
  have b := congrArg (transport D⁻¹) r
  rwa [transport_comp,transport_comp,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp a),
    transport_one,transport_one] at b

/-! The only missing coefficients are between distinct old top labels. They remain legal after application of the computed transfer matrix. -/
section
variable {q : Fin n → Y}

def boundary (q : Fin n → Y) (C : Matrix (Fin n) (Fin n) F) := C - onChildren q C

theorem outgoing (v : Alt C) : Alt (boundary q (transport D C)) := by
  intro x
  rw [boundary,Matrix.sub_mulVec,dotProduct_sub,transport_alt D v x,
    onChildren_alt q (transport_alt D v) x,sub_self]

def AllowedAcross (q : Fin n → Y) (p σ : Fin n → ℤ) (C : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, q i ≠ q j → C i j ≠ 0 → 0 ≤ p i + p j ∧ σ i + σ j = 0

theorem outer_ok (e : ChildrenAt τ q a κ β C D M W π p P color)
    (v : Alt C) (h : AllowedAcross q P (Branched.signs color) C) :
    Legal p (tones n a) (matrixForm (outgoing (D:=D) (q:=q) v)) := by
  intro i j y
  rw [matrix_at,boundary,Matrix.sub_apply] at y
  by_cases b : q i = q j
  · rw [onChildren_same b,sub_self] at y
    exact (y rfl).elim
  rw [onChildren_diff b,sub_zero] at y
  obtain ⟨k,l,d,u,g⟩ := transport_trace y
  obtain ⟨f,w⟩ := h k l (by rwa [← e.split i k d,← e.split j l u]) g
  refine ⟨f.trans (add_le_add (e.price i k d) (e.price j l u)),?_⟩
  unfold tones Branched.signs
  rw [e.sides i k d,e.sides j l u]
  exact w

end

/-! Terminal labels, potentials, primal basis and individual charged lengths coincide with those of the original input. -/
theorem raised_together (z : Taped (orderTag n κ).Known r o β π p σ T A₀)
    (t : respects root β) (c : β.together i j) :
    Connected root κ (o+β.nodes) i j := by
  induction z with
  | void => exact c.elim
  | @pair a b d _ _ _ _ _ _ =>
    left
    have e : root d = root b := t
    rcases c with ⟨u,g⟩
    rcases u with rfl|rfl <;> rcases g with rfl|rfl <;> first | rfl | exact e | exact e.symm
  | @merge o γ η _ _ _ _ _ _ _ _ _ _ h v =>
    rw [Spin.Structure.nodes,← Nat.add_assoc]
    rcases c with m|m
    · exact (h t.1 m).imp_right (fun a => a.mono (Nat.le_add_right _ _))
    exact v t.2 m
  | raise _ _ _ _ _ _ _ _ _ e _ =>
    rw [Spin.Structure.nodes,← Nat.add_assoc]
    exact .inr ⟨_,Nat.lt_succ_self _,(e.area _).mpr c.1,(e.area _).mpr c.2⟩
  | adjust _ _ _ h => exact h t c

theorem final_label (idp : ∀ i, root (root i) = root i) (b : Binary root)
    (z : Taped (orderTag n κ).Known r 0 β π p σ T A₀)
    (t : respects root β) (full : β.zone = Set.univ) (size : κ.1 = β.nodes) (i j : Fin n) :
    owner root κ κ.1 i = owner root κ κ.1 j ↔ β.together i j := by
  have f : (orderTag n κ).Fresh 0 β.zone := by intro k u;omega
  have d (k) (u : k < κ.1) : Domain root κ k :=
    domains b z t f (Nat.zero_le _) (by rw [Nat.zero_add,← size];exact u)
  rw [parts idp d,size,← Nat.zero_add β.nodes]
  refine ⟨?_,raised_together z t⟩
  rintro (h|h)
  · exact closed_pair b z.built t (by rw [full];exact Set.mem_univ _) h
  exact z.past f (by rw [full];exact Set.mem_univ _) h

theorem final_cost (z : Taped (Refill.tag y n).Known r 0 β π p σ T A₀)
    (full : β.zone = Set.univ) (size : y.count = β.nodes)
    (cost : ∀ i, π i = y.table.2 i.val) : y.price n y.count = p := by
  rw [size,← Nat.zero_add β.nodes]
  exact funext fun i => previous z (by intro k u;omega) (fun i _ => cost i) i
    (by rw [full];exact Set.mem_univ _)

theorem final_basis (z : Taped (orderTag n κ).Known r 0 β π p σ T A₀)
    (size : κ.1 = β.nodes) : basis n κ κ.1 = mat A₀ := by
  rw [size,← Nat.zero_add β.nodes,under z]
  rfl

theorem final_length (root : Fin n → Fin n) (y : Refill.File F) (H₀ : Form F (Fin n → F))
    (i : Fin n) : (route root y H₀).tall y.count i = (spanAt y.tape i.val : ℤ) := by
  rw [Route.tall,spanAt,partialSpan,Nat.cast_sum]
  apply sum_congr rfl
  intro m _
  rw [Nat.cast_ite,Nat.cast_zero]
  exact if_congr Iff.rfl rfl rfl

/-! Only stored data and the rising leaf charges enter a whole-tree repair. The description includes the original physical layout and the exact initial charge vector. -/
section
open Postorder.Split Contacts.Remap.Runs
variable {cuts : Postorder.Split.Table} {init π' p' : Fin n → ℤ} {κ' : Replace.Packet F}
  {γ : Spin.Structure (Fin n)} {H : Form F (Fin n → F)}

structure Source (τ : Reprice.Task X n) (y : Refill.File F) (r : Bool)
    (β : Spin.Structure (Fin n)) (π p init : Fin n → ℤ)
    (J C : Matrix (Fin n) (Fin n) F) (W : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  book : Footprint r y.tape β (Recording.label τ) π p (tones n y.rows) J C W
  rows : y.rows ≤ n
  cost : ∀ i, π i = y.table.2 i.val
  toll : Tolls τ init
  same : Twins (Recording.label τ) (tones n y.rows)
  side : Colored J (rowBits n y.rows)
  rise : ∀ i, π i ≤ init i

theorem Source.empty (e : Source τ y r β π p init J C W)
    (i j) (b : Recording.label τ i = Recording.label τ j) : J i j = 0 := by
  have a := e.same i j b
  by_contra u
  have t := e.side i j u
  cases f : rowBits n y.rows i <;> cases d : rowBits n y.rows j <;>
    simp [tones,Branched.signs,d,f] at t a

abbrev replay (τ : Reprice.Task X n) (y : Refill.File F) (H : Form F (Fin n → F)) :=
  route (Recording.label τ) y H

structure Scene (τ : Reprice.Task X n) (y : Refill.File F) (r : Bool)
    (β : Spin.Structure (Fin n)) (p init : Fin n → ℤ)
    (J C : Matrix (Fin n) (Fin n) F) (W : (Fin n → F) →ₗ[F] (Fin n → F))
    (cuts : Postorder.Split.Table) (H : Form F (Fin n → F)) : Prop where
  raw : physical H = J
  flow : Schedule (replay τ y H) (rowBits n y.rows) y.count cuts
  low : r = true → ∀ k < y.count, HalfOpen (replay τ y H) k
  start : CheckPoint τ (replay τ y H) y.rows (rowBits n y.rows) init 0 (firstTape F n) init init
  end_price : y.price n y.count = p
  end_basis : basis n y.tape y.count = W
  end_matrix : (replay τ y H).contact y.count = C
  chart : J = Uncut.change C W
  groups : ∀ i j, owner (Recording.label τ) y.tape y.count i =
    owner (Recording.label τ) y.tape y.count j ↔ β.together i j
  cross : AllowedAcross (owner (Recording.label τ) y.tape y.count) p (tones n y.rows) C

/-! No independent hypothesis on intermediate states is needed. Every source with a valid cut array yields a complete sequence of verified single-pivot invocations. -/
set_option maxHeartbeats 1200000 in
theorem Source.scene (e : Source τ y r β π p init J C W)
    (blocks : Blocks y.count (fun k => (y.flags k).1) cuts) :
    ∃ H, Scene τ y r β p init J C W cuts H := by
  obtain ⟨T,A₀,H₀,g,m,w,z,t,f⟩ := e.book.saved
  have idp (i) : Recording.label τ (Recording.label τ i) = Recording.label τ i := by
    simp [Recording.label]
  have s : Colored (physical (forestForm H₀ A₀)) (rowBits n y.rows) := f.symm ▸ e.side
  obtain ⟨u,h⟩ := faithful idp (Phys.Reader.binary τ) (y:=y) g e.book.pairs e.cost
    e.book.size z s blocks
  have d : basis n y.tape y.count = W := (final_basis g.taped e.book.size).trans m
  have b := final_label idp (Phys.Reader.binary τ) g.taped e.book.pairs e.book.full e.book.size
  refine ⟨_,f,u,h,initial g.taped.built e.rows e.book.full e.book.pairs e.toll e.same ?_
    (fun i j => Iff.rfl) rfl ?_,final_cost (y:=y) g.taped e.book.full e.book.size e.cost,
    d,final_matrix u.rows rfl ?_,e.book.chart,b,?_⟩
  · intro i
    exact (e.cost i).symm.trans_le (e.rise i)
  · intro i j q
    exact (congrFun (congrFun f i) j).trans (e.empty i j q)
  · change physical (forestForm H₀ A₀) = Uncut.change C (basis n y.tape y.count)
    rw [d,f,e.book.chart]
  intro i j a x
  exact w i j (by rw [t i j (mt (b i j).mpr a)];exact x)

end

end NR53.Repair.Actual.Old
