import NR53.WideLabCircuitSchedule

/-! A local operation fixes every other basis vector and every coordinate functional there. Its added alternating form is supported within the same block. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Circuit
open Matrix Finset Module Skew Crop
open scoped Classical
variable {F I J : Type} [Field F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "E" => Ext F (J → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
variable {e : I ↪ J} {z z' y : J} {W : List J}
  {L S : Set I} {a b i j : I} {X : List I}
  {A H Z : Form F (I → F)} {K : Form F (J → F)}
  {P : (J → F) →ₗ[F] (I → F)} {B C G : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {M : (I → F) ≃ₗ[F] (I → F)} {f : (I → F) →ₗ[F] (I → F)}
  {p s : I → ℤ}
variable {V₀ : Type} {g h : V₀} {l : List V₀}
variable {O T U : Set J} {Q R N : Part F J} {pieces edits : V₀ → Part F J}
  {groups : V₀ → Set J}

structure Quiet (O : Set J) (Q : Part F J) : Prop where
  fixed : ∀ i ∉ O, Q.transfer (axis F i) = axis F i
  row : ∀ i ∉ O, ∀ x, Q.transfer x i = x i
  off : ∀ i ∉ O, Q.contact.val (axis F i) = 0

theorem Quiet.blank (O : Set J) : Quiet O (Part.blank F J) :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem Quiet.more (v : Quiet O Q) (u : O ⊆ T) : Quiet T Q :=
  ⟨fun i d => v.fixed i (mt (@u i) d),fun i d => v.row i (mt (@u i) d),
    fun i d => v.off i (mt (@u i) d)⟩

theorem Quiet.serial (v : Quiet O Q) (u : Quiet O R) : Quiet O (Q.serial R) := by
  refine ⟨?_,?_,?_⟩
  · intro i d
    change R.transfer (Q.transfer (axis F i)) = _
    rw [v.fixed _ d,u.fixed _ d]
  · intro i d x
    change R.transfer (Q.transfer x) i = _
    rw [u.row _ d,v.row _ d]
  intro i d
  apply LinearMap.ext
  intro x
  change Q.contact.val (axis F i) x + R.contact.val (Q.transfer (axis F i)) (Q.transfer x) = 0
  rw [v.off _ d,v.fixed _ d,u.off _ d,LinearMap.zero_apply,LinearMap.zero_apply,add_zero]

theorem Quiet.series (a : ∀ g ∈ l, Quiet O (pieces g)) :
    Quiet O (Part.series pieces l) := by
  induction l with
  | nil => exact .blank _
  | cons g l ih =>
    exact (a g (List.mem_cons_self ..)).serial
      (ih (fun h t => a h (List.mem_cons_of_mem _ t)))

theorem linear_support {D₀ : Type} [AddCommGroup D₀] [Module F D₀]
    {f g : (J → F) →ₗ[F] D₀} (v : ∀ i ∉ O, f (axis F i) = g (axis F i))
    {x : J → F} (u : ∀ i ∈ O, x i = 0) : f x = g x := by
  have e : x = ∑ i, x i • axis F i := by
    ext j
    simp [Finset.sum_apply,axis,Pi.single_apply]
  rw [e,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  by_cases p : i ∈ O
  · rw [u i p,zero_smul,map_zero,map_zero]
  rw [map_smul,map_smul,v i p]

theorem Quiet.idle (v : Quiet O Q) {x : J → F} (u : ∀ i ∈ O, x i = 0) :
    Q.transfer x = x :=
  linear_support (g:=LinearMap.id) v.fixed u

theorem Quiet.blanket (v : Quiet O Q) {x : J → F} (u : ∀ i ∈ O, x i = 0) :
    Q.contact.val x = 0 :=
  linear_support (g:=0) v.off u

/-! Operations at disjoint cells may be transposed. No assumption on the contacts between the two cells is needed. -/
theorem Quiet.composite (v : Quiet O Q) (u : Quiet T R) (d : Disjoint O T)
    (x : J → F) :
    Q.transfer (R.transfer x) = Q.transfer x + (R.transfer x - x) := by
  have q := v.idle (x:=R.transfer x - x) (by
    intro i m
    rw [Pi.sub_apply,u.row i (Set.disjoint_left.mp d m),sub_self])
  rw [map_sub] at q
  rw [← q]
  abel

theorem Quiet.substitution (v : Quiet O Q) (u : Quiet T R) (d : Disjoint O T)
    (x y : J → F) :
    Q.contact.val (R.transfer x) (R.transfer y) = Q.contact.val x y := by
  have keep (a : J → F) : Q.contact.val (R.transfer a) = Q.contact.val a := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply v.blanket
    intro i m
    rw [Pi.sub_apply,u.row i (Set.disjoint_left.mp d m),sub_self]
  rw [keep,Q.contact.skew,keep,Q.contact.skew y,neg_neg]

theorem Part.ext' (p : Q.transfer = R.transfer) (b : Q.contact = R.contact) : Q = R := by
  cases Q; cases R
  cases p; cases b; rfl

theorem Quiet.commute (v : Quiet O Q) (u : Quiet T R) (d : Disjoint O T) :
    Q.serial R = R.serial Q := by
  apply Part.ext'
  · apply LinearMap.ext
    intro x
    change R.transfer (Q.transfer x) = Q.transfer (R.transfer x)
    rw [v.composite u d,u.composite v d.symm]
    abel
  apply form_ext
  intro i j
  let x := axis F i
  let y := axis F j
  change Q.contact.val x y + R.contact.val (Q.transfer x) (Q.transfer y) =
    R.contact.val x y + Q.contact.val (R.transfer x) (R.transfer y)
  rw [u.substitution v d.symm,v.substitution u d,add_comm]

theorem Part.assoc (Q R N : Part F J) :
    (Q.serial R).serial N = Q.serial (R.serial N) :=
  Part.ext' rfl (Part.serial_add ..)

theorem Part.one (Q : Part F J) : (Part.blank F J).serial Q = Q :=
  Part.ext' rfl (Part.blank_add _)

/-! All first operations may be processed together, then all second operations. Within a cell the order is unchanged. -/
theorem Quiet.gather
    (m : ∀ g, Quiet (groups g) (pieces g))
    (t : ∀ g, Quiet (groups g) (edits g))
    (d : ∀ i j, i ≠ j → Disjoint (groups i) (groups j)) (n : l.Nodup) :
    Part.series (fun g => (pieces g).serial (edits g)) l =
      (Part.series pieces l).serial (Part.series edits l) := by
  induction l with
  | nil => exact (Part.one _).symm
  | cons g l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    have y : Quiet (groups g)ᶜ (Part.series pieces l) := by
      apply Quiet.series
      intro h w
      apply (m h).more
      intro i q
      exact Set.disjoint_left.mp (d h g (fun r => a (r ▸ w))) q
    have f := (t g).commute y disjoint_compl_right
    rw [Part.series,Part.series,Part.series,ih b,Part.assoc,← Part.assoc (edits g),f,
      Part.assoc (Part.series pieces l),Part.assoc]

/-! Pointwise formulas for extending an input map to all mandatory positions. -/
theorem incl_zero (h : y ∉ Set.range e) (x : I → F) : incl F e x y = 0 := by
  have w : (coord F y).comp (incl F e) = 0 := by
    apply (Pi.basisFun F I).ext
    intro i
    rw [Pi.basisFun_apply]
    change coord F y (incl F e (axis F i)) = 0
    rw [incl_axis]
    have d : y ≠ e i := fun f => h ⟨i,f.symm⟩
    simp [coord,axis,d]
  exact LinearMap.congr_fun w x

theorem extend_value (e : I ↪ J) (f : (I → F) →ₗ[F] (I → F)) (x : J → F) (i : I) :
    extend e f x (e i) = f (Crop.take F e x) i := by
  let t := Crop.take F e x
  let v := f t - t
  have m : incl F e v (e i) = v i := congrFun (take_incl e v) i
  change x (e i) + incl F e v (e i) = _
  rw [m]
  change t i + (f t i - t i) = f t i
  abel

theorem extend_row (h : y ∉ Set.range e) (f : (I → F) →ₗ[F] (I → F)) (x : J → F) :
    extend e f x y = x y := by
  simp [extend,incl_zero h]

theorem previous_row (h : Confined B L) (i : I) (m : i ∉ L) (x : I → F) :
    mat B x i = x i := by
  change (vac (B 1))⁻¹ * vac (cut (coord F i) (B (gen F x))) = _
  rw [← away_cut h.remote h.inside m,h.one,map_one,inv_one,one_mul]
  have t := h.one
  rw [show cut (coord F i) (gen F x) = (x i) • (1 : D) from by
    simpa [coord] using (cut_gen (coord F i) x (1:D)),map_smul,t]
  simp

/-! Local parts for a flip, a one-particle transformation, and a pairing. -/
def direct (e : I ↪ J) (f : (I → F) →ₗ[F] (I → F)) (A : Form F (I → F)) : Part F J :=
  ⟨extend e f,Pad e A⟩

def moving (F : Type) [Field F] (y z : J) : Part F J := ⟨slot F y z,arc z (coord F y)⟩

def transport (e : I ↪ J) (M : (I → F) ≃ₗ[F] (I → F)) : Part F J :=
  direct e M.toLinearMap (emptyForm F I)

def join (e : I ↪ J) (Z : Form F (I → F)) : Part F J := ⟨LinearMap.id,Pad e Z⟩

theorem Quiet.direct (u : ∀ i ∉ L, f (axis F i) = axis F i)
    (d : ∀ i ∉ L, ∀ x, f x i = x i) (v : ∀ i ∉ L, A.val (axis F i) = 0)
    (t : ∀ i ∈ L, e i ∈ O) : Quiet O (direct e f A) := by
  refine ⟨?_,?_,?_⟩
  · intro y c
    by_cases h : y ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      change extend e f _ = _
      rw [← incl_axis,extend_on,u i (mt (t i) c)]
    exact extend_out h _
  · intro y c x
    by_cases h : y ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [Circuit.direct,extend_value,d i (mt (t i) c)]
      rfl
    exact extend_row h _ _
  intro y c
  apply LinearMap.ext
  intro x
  change A.val (Crop.take F e (axis F y)) (Crop.take F e x) = 0
  by_cases h : y ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    rw [take_axis,v i (mt (t i) c),LinearMap.zero_apply]
  rw [take_out h,map_zero,LinearMap.zero_apply]

theorem Quiet.moving (b : y ∈ O) (u : z ∈ O) : Quiet O (moving F y z) := by
  have hb (i) (m : i ∉ O) : y ≠ i := fun e => m (e ▸ b)
  have hu (i) (m : i ∉ O) : z ≠ i := fun e => m (e ▸ u)
  refine ⟨fun i m => slot_off (hb i m) (hu i m),?_,?_⟩
  · intro i m x
    simp [Circuit.moving,slot,kick_apply,axis,(hb i m).symm,(hu i m).symm]
  intro i m
  change (arc z (coord F y)).val _ = _
  rw [arc_val]
  simp [coord,axis,hb i m,hu i m]

/-! A gate factors into the exact four operations, with the addition before the second congruence explicit. -/
theorem gate_serial (e : I ↪ J) (a b : I) (z z' : J) (M : (I → F) ≃ₗ[F] (I → F))
    (Z : Form F (I → F)) (C : Op) :
    gate e a b z z' M Z C =
      (direct e (mat C) (form C)).serial
        ((moving F (e a) z').serial
          ((transport e M).serial ((join e Z).serial (moving F (e b) z)))) := by
  apply Part.ext'
  · rfl
  apply form_ext
  intro i j
  simp only [Part.serial,Part.add,gate,direct,moving,transport,join,Pad,emptyForm,
    Form.plus,Form.pull,LinearMap.add_apply,LinearMap.coe_mk,LinearMap.comp_apply,
    LinearMap.zero_apply,LinearMap.id_apply,AddHom.coe_mk,zero_add]

theorem Quiet.entrance (h : Confined B L) (t : ∀ i ∈ L, e i ∈ O) :
    Quiet O (Circuit.direct e (mat B) (form B)) :=
  .direct (fun _ u => old_axis h u) (previous_row h) (fun _ u => h.remote.no_contact u) t

theorem Quiet.middle (v : Compact L S p s a b M Z G) (t : ∀ i ∈ L, e i ∈ O) :
    Quiet O (transport e M) ∧ Quiet O (join e Z) := by
  refine ⟨.direct v.locality (fun i d => v.sparse i (mt (@v.marks i) d))
    (fun _ _ => rfl) t,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
  exact (Quiet.direct (f:=LinearMap.id) (fun _ _ => rfl)
    (fun _ _ _ => rfl) v.zero t).off

/-! Reading a row, column, or contact only requires the local part at the corresponding cell. -/
theorem Quiet.field (v : Quiet O Q) (u : Quiet T R) (d : Disjoint O T) (b : z ∈ O) :
    (Q.serial R).transfer (axis F z) = Q.transfer (axis F z) ∧
    (Q.serial R).contact.val (axis F z) = Q.contact.val (axis F z) := by
  have f (i) (c : i ∈ T) : Q.transfer (axis F z) i = 0 := by
    have k : i ≠ z := fun e => Set.disjoint_left.mp d b (e ▸ c)
    rw [v.row i (Set.disjoint_left.mp d.symm c)]
    simp [axis,k]
  refine ⟨u.idle f,?_⟩
  apply LinearMap.ext
  intro x
  change Q.contact.val (axis F z) x + R.contact.val (Q.transfer (axis F z)) (Q.transfer x) = _
  rw [u.blanket f,LinearMap.zero_apply,add_zero]

theorem Quiet.active (m : ∀ g, Quiet (groups g) (pieces g))
    (d : ∀ i j, i ≠ j → Disjoint (groups i) (groups j))
    (n : l.Nodup) (b : g ∈ l) (a : z ∈ groups g) :
    (Part.series pieces l).transfer (axis F z) = (pieces g).transfer (axis F z) ∧
    (Part.series pieces l).contact.val (axis F z) = (pieces g).contact.val (axis F z) := by
  induction l with
  | nil => cases b
  | cons h l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp n
    rw [Part.series]
    rcases List.mem_cons.mp b with s|k
    · subst h
      have y : Quiet (groups g)ᶜ (Part.series pieces l) := by
        apply Quiet.series
        intro i w
        apply (m i).more
        intro j c
        exact Set.disjoint_left.mp (d i g (fun r => u (r ▸ w))) c
      exact (m g).field y disjoint_compl_right a
    obtain ⟨t,o⟩ := ih v k
    have f := d g h (fun e => u (e ▸ k))
    have e := Set.disjoint_left.mp f a
    constructor
    · change (Part.series pieces l).transfer ((pieces h).transfer (axis F z)) = _
      rwa [(m h).fixed z e]
    apply LinearMap.ext
    intro x
    let t := (pieces h).transfer
    change (pieces h).contact.val (axis F z) x +
      (Part.series pieces l).contact.val ((pieces h).transfer (axis F z)) (t x) = _
    rw [(m h).off z e,(m h).fixed z e,LinearMap.zero_apply,zero_add,o]
    have y := (m g).substitution (m h) f (axis F z) x
    rw [(m h).fixed z e] at y
    exact y

theorem Quiet.idle_axis (m : ∀ g, Quiet (groups g) (pieces g))
    (a : ∀ g ∈ l, z ∉ groups g) :
    (Part.series pieces l).transfer (axis F z) = axis F z ∧
    (Part.series pieces l).contact.val (axis F z) = 0 := by
  have y : Quiet ({z} : Set J)ᶜ (Part.series pieces l) := by
    apply Quiet.series
    intro i w
    apply (m i).more
    intro j c h
    exact a i w ((Set.mem_singleton_iff.mp h) ▸ c)
  exact ⟨y.fixed _ (by simp),y.off _ (by simp)⟩

/-! Extend disjoint cuts by their two reserved positions. Disjointness still holds when entry and exit pivots coincide. -/
def Slots.cell (q : Slots V₀ e) (L : V₀ → Set I) (g : V₀) : Set J :=
  {y | (∃ i ∈ L g, e i = y) ∨ y = q.src g ∨ y = q.dst g}

theorem Slots.plain (q : Slots V₀ e) (L : V₀ → Set I) (g : V₀) (i : I) :
    e i ∈ q.cell L g ↔ i ∈ L g := by
  constructor
  · rintro (⟨j,v,u⟩|a|b)
    · exact e.injective u ▸ v
    · exact (q.newSrc _ ⟨i,a⟩).elim
    · exact (q.newDst _ ⟨i,b⟩).elim
  exact fun t => .inl ⟨i,t,rfl⟩

theorem Slots.at_source (q : Slots V₀ e) (L : V₀ → Set I) (g h : V₀) :
    q.src h ∈ q.cell L g ↔ h = g := by
  constructor
  · rintro (⟨j,_,u⟩|a|b)
    · exact (q.newSrc _ ⟨j,u⟩).elim
    · exact q.src.injective a
    · exact (q.apart _ _ b).elim
  rintro rfl
  exact .inr (.inl rfl)

theorem Slots.at_destination (q : Slots V₀ e) (L : V₀ → Set I) (g h : V₀) :
    q.dst h ∈ q.cell L g ↔ h = g := by
  constructor
  · rintro (⟨j,_,u⟩|a|b)
    · exact (q.newDst _ ⟨j,u⟩).elim
    · exact (q.apart _ _ a.symm).elim
    · exact q.dst.injective b
  rintro rfl
  exact .inr (.inr rfl)

theorem Slots.cells_separate (q : Slots V₀ e) {L : V₀ → Set I}
    (d : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (g h : V₀) (u : g ≠ h) : Disjoint (q.cell L g) (q.cell L h) := by
  apply Set.disjoint_left.mpr
  rintro y (⟨j,v,rfl⟩|rfl|rfl) c
  · exact Set.disjoint_left.mp (d _ _ u) v ((q.plain ..).mp c)
  · exact u ((q.at_source ..).mp c)
  exact u ((q.at_destination ..).mp c)

/-! The same mandatory positions serve after deleting any set of ordinary coordinates whose labels do not survive. -/
section
variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀]
  {u : I₀ ↪ I} {B₀ : Ext F (I₀ → F) ≃ₗ[F] Ext F (I₀ → F)}
  {A₀ : Form F (I₀ → F)}

theorem incl_compose (u : I₀ ↪ I) (e : I ↪ J) :
    incl F (u.trans e) = (incl F e).comp (incl F u) := by
  apply (Pi.basisFun F I₀).ext
  intro i
  rw [Pi.basisFun_apply]
  change incl F (u.trans e) (axis F i) = incl F e (incl F u (axis F i))
  rw [incl_axis,incl_axis,incl_axis]
  rfl

theorem Route.crop (r : Route e (Pad u A₀) B K W P) (v : Tracks u B B₀) :
    Route (u.trans e) A₀ B₀ K W ((Crop.take F u).comp P) := by
  refine ⟨r.unique,?_,?_⟩
  · rintro i q ⟨j,t⟩
    exact r.outside i q ⟨u j,t⟩
  intro x
  rw [incl_compose,compose,compose,r.exact,v,Pad,← Form.natural,take_push]

end

end NR53.Wedge.Spin.Deferred.Circuit
