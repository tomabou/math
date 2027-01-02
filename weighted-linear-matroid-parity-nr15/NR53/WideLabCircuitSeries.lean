import NR53.WideLabLedgerSelected

/-! Reserve two extra coordinates per cut through an embedding. Matrix transformations extend by identity away from real axes. -/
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

theorem compose {U : Type} (f : (U → F) →ₗ[F] (J → F)) (g : (J → F) →ₗ[F] (I → F))
    (x : Ext F (U → F)) :
    push (g.comp f) x = push g (push f x) := by
  induction x using Wedge.induction with
  | scalar => rw [AlgHom.commutes,AlgHom.commutes,AlgHom.commutes]
  | add _ _ h g => rw [map_add,map_add,map_add,h,g]
  | left _ _ h => rw [map_mul,map_mul,map_mul,push_gen,push_gen,push_gen,h];rfl

def extend (e : I ↪ J) (f : (I → F) →ₗ[F] (I → F)) : (J → F) →ₗ[F] (J → F) :=
  LinearMap.id + (incl F e).comp ((f - LinearMap.id).comp (Crop.take F e))

theorem extend_on (e : I ↪ J) (f : (I → F) →ₗ[F] (I → F)) (x : V) :
    extend e f (incl F e x) = incl F e (f x) := by
  simp only [extend,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,
    take_incl,LinearMap.sub_apply,map_sub]
  abel

theorem extend_out (u : z ∉ Set.range e) (f : (I → F) →ₗ[F] (I → F)) :
    extend e f (axis F z) = axis F z := by
  simp [extend,take_out u]

theorem extend_push (e : I ↪ J) (f : (I → F) →ₗ[F] (I → F)) (x : D) :
    push (extend e f) (push (incl F e) x) = push (incl F e) (push f x) := by
  rw [← compose,← compose]
  exact congrArg (fun (l : (I → F) →ₗ[F] (J → F)) => push l x)
    (LinearMap.ext (extend_on e f))

theorem external (u : z ∉ Set.range e) (x : D) :
    cut (coord F z) (push (incl F e) x) = 0 := by
  have h : (coord F z).comp (incl F e) = 0 := by
    apply (Pi.basisFun F I).ext
    intro i
    rw [Pi.basisFun_apply]
    change coord F z (incl F e (axis F i)) = 0
    have d : z ≠ e i := fun d => u ⟨i,d.symm⟩
    rw [incl_axis]
    simp [coord,axis,d]
  rw [cut_push,h,map_zero,LinearMap.zero_apply,map_zero]

theorem flip_embed (e : I ↪ J) (i : I) (x : D) :
    flip F (e i) (push (incl F e) x) = push (incl F e) (flip F i x) := by
  have h : (coord F (e i)).comp (incl F e) = coord F i := by
    apply (Pi.basisFun F I).ext
    intro j
    rw [Pi.basisFun_apply]
    change coord F (e i) (incl F e (axis F j)) = coord F i (axis F j)
    rw [incl_axis]
    simp [coord,axis,Pi.single_apply,e.injective.eq_iff]
  rw [flip_apply,flip_apply,map_add,map_mul,into,cut_push,h]

theorem turn_embed (e : I ↪ J) (X : List I) (x : D) :
    toggle F (X.map e) (push (incl F e) x) = push (incl F e) (toggle F X x) := by
  induction X with
  | nil => rfl
  | cons i X h => rw [List.map_cons,toggle_cons,toggle_cons,h,flip_embed]

/-! A route through a larger matrix records an ordered word of mandatory axes and the exact map carrying all tests back to the original axes. -/
structure Route (e : I ↪ J) (A : Form F (I → F)) (B : Op)
    (K : Form F (J → F)) (W : List J) (P : (J → F) →ₗ[F] (I → F)) : Prop where
  unique : W.Nodup
  outside : ∀ z ∈ W, z ∉ Set.range e
  exact : ∀ x, push P (marked K W (push (incl F e) x)) = A.C (B x)

theorem Route.start (e : I ↪ J) (A : Form F (I → F)) :
    Route e A (LinearEquiv.refl F D) (A.pull (Crop.take F e)) [] (Crop.take F e) := by
  refine ⟨List.nodup_nil,by simp,?_⟩
  intro x
  change push (Crop.take F e) ((A.pull (Crop.take F e)).C (1 * push (incl F e) x)) = A.C x
  rw [one_mul,← Form.natural,take_push]

theorem Route.lower (r : Route e A B K W P) (H : Form F (I → F)) :
    Route e A ((pairing H).trans B)
      ((H.pull (Crop.take F e)).plus K) W P := by
  refine ⟨r.unique,r.outside,?_⟩
  intro x
  have t : (H.pull (Crop.take F e)).pull (incl F e) = H := by
    apply form_ext
    intro i j
    change H.val (Crop.take F e (incl F e (axis F i))) (Crop.take F e (incl F e (axis F j))) =
      H.val (axis F i) (axis F j)
    rw [take_incl,take_incl]
  have m (i) (g : i ∈ W) : (H.pull (Crop.take F e)).val (axis F i) = 0 := by
    apply LinearMap.ext
    intro x
    change H.val (Crop.take F e (axis F i)) (Crop.take F e x) = 0
    rw [take_out (r.outside _ g),map_zero,LinearMap.zero_apply]
  rw [marked_contact _ _ m,Form.natural,t,r.exact]
  rfl

theorem Route.pass (r : Route e A B K W P) (M : (I → F) ≃ₗ[F] (I → F)) :
    Route e A ((change M).trans B)
      (K.pull (extend e M.toLinearMap)) W (P.comp (extend e M.toLinearMap)) := by
  refine ⟨r.unique,r.outside,?_⟩
  intro x
  rw [compose,marked_change _ _ (fun i h => extend_out (r.outside _ h) _),
    extend_push,r.exact]
  rfl

theorem Route.mark (r : Route e A B K W P) (b : I) (u : z ∉ Set.range e) (n : z ∉ W) :
    Route e A ((flip F b).trans B) (inserted (e b) z K) (W++[z])
      (P.comp (slot F (e b) z)) := by
  have t : e b ≠ z := fun h => u ⟨b,h⟩
  have f (i) (h : i ∈ W) : e b ≠ i ∧ z ≠ i :=
    ⟨fun v => r.outside _ h ⟨b,v⟩,fun v => n (v ▸ h)⟩
  refine ⟨List.nodup_append.mpr ⟨r.unique,by simp,by
    intro i h j m k
    exact (f _ h).2 ((k.trans (List.mem_singleton.mp m)).symm)⟩,?_,?_⟩
  · intro i h
    rcases List.mem_append.mp h with m|m
    · exact r.outside _ m
    · exact (List.mem_singleton.mp m).symm ▸ u
  intro x
  rw [compose,slot_marked _ t (external u x) f,flip_embed,r.exact]
  rfl

/-! A confined entrance subtree is represented by its form and its one-particle matrix. The scale is one on the vacuum. -/
theorem Route.previous (r : Route e A B K W P) (u : C 1 = 1) (op : Spin C) :
    Route e A (C.trans B)
      (((form C).pull (Crop.take F e)).plus (K.pull (extend e (mat C)))) W
      (P.comp (extend e (mat C))) := by
  refine ⟨r.unique,r.outside,?_⟩
  intro x
  have c : vac (C 1) ≠ 0 := by rw [u,map_one];exact one_ne_zero
  have t : ((form C).pull (Crop.take F e)).pull (incl F e) = form C := by
    apply form_ext
    intro i j
    exact by rw [at_entry];change (form C).val (Crop.take F e (axis F (e i)))
                               (Crop.take F e (axis F (e j))) = _
             rw [take_axis,take_axis]
  have m (i) (g : i ∈ W) : ((form C).pull (Crop.take F e)).val (axis F i) = 0 := by
    apply LinearMap.ext
    intro x
    change (form C).val (Crop.take F e (axis F i)) (Crop.take F e x) = 0
    rw [take_out (r.outside _ g),map_zero,LinearMap.zero_apply]
  rw [compose,marked_contact _ _ m,Form.natural,t,
    marked_change _ _ (fun i h => extend_out (r.outside _ h) _),extend_push,r.exact,
    LinearEquiv.trans_apply,factor op c x,u,mul_one]

structure Part (F J : Type) [Field F] where
  transfer : (J → F) →ₗ[F] (J → F)
  contact : Form F (J → F)

def Part.add (Q : Part F J) (K : Form F (J → F)) := Q.contact.plus (K.pull Q.transfer)

def Pad (e : I ↪ J) (A : Form F (I → F)) := A.pull (Crop.take F e)

/-! The entire operation at one cut gives an explicit transfer matrix and a local summand, independent of the outside form. -/
def gate (e : I ↪ J) (a b : I) (z z' : J) (M : (I → F) ≃ₗ[F] (I → F))
    (Z : Form F (I → F)) (C : Op) : Part F J :=
  let O := extend e (mat C)
  let T := extend e M.toLinearMap
  let R := slot F (e a) z'
  let S := slot F (e b) z
  let α := arc z' (coord F (e a))
  let β := arc z (coord F (e b))
  ⟨((S.comp T).comp R).comp O,
    (Pad e (form C)).plus ((α.plus ((((Pad e Z).plus β).pull T).pull R)).pull O)⟩

theorem gate_add (e : I ↪ J) (a b : I) (z z' : J) (M : (I → F) ≃ₗ[F] (I → F))
    (Z : Form F (I → F)) (C : Op) (K : Form F (J → F)) :
    (gate e a b z z' M Z C).add K =
      (Pad e (form C)).plus ((inserted (e a) z'
        (((Pad e Z).plus (inserted (e b) z K)).pull (extend e M.toLinearMap))).pull
          (extend e (mat C))) := by
  apply form_ext
  intro i j
  simp only [gate,Part.add,inserted,Form.plus,Form.pull,LinearMap.add_apply,
    LinearMap.coe_mk,LinearMap.comp_apply,AddHom.coe_mk]
  abel

theorem Route.attach (r : Route e A B K W P) (a b : I) (M : (I → F) ≃ₗ[F] (I → F))
    (Z : Form F (I → F)) (u : C 1 = 1) (op : Spin C)
    (o : z ∉ Set.range e) (o' : z' ∉ Set.range e) (d : z' ≠ z)
    (n : z ∉ W) (n' : z' ∉ W) :
    let Q := gate e a b z z' M Z C
    Route e A ((C.trans (bundle a b M Z)).trans B) (Q.add K) (W++[z]++[z'])
      (P.comp Q.transfer) := by
  dsimp only
  rw [gate_add]
  have n₁ : z' ∉ W++[z] := by simp [n',d]
  exact ((((r.mark b o n).lower Z).pass M).mark a o' n₁).previous u op

/-! The old scalar and each dual test after the full ordered reversal are read from precisely the same extended matrix. -/
theorem Route.nodup (r : Route e A B K W P) (u : X.Nodup) :
    (X.map e ++ W.reverse).Nodup := by
  have h : ∀ y ∈ X.map e, y ∈ Set.range e :=
    fun y t => let ⟨i,_,v⟩ := List.mem_map.mp t; ⟨i,v⟩
  exact append_outside h (u.map e.injective) (List.nodup_reverse.mpr r.unique)
    (fun y t => r.outside _ (List.mem_reverse.mp t))

theorem Route.apply (r : Route e A B K W P) (X : List I) {x : D}
    (u : OnAxes (Set.range e) (push (incl F e) x)) :
    push P (rootFlip K (X.map e ++ W.reverse) (push (incl F e) x)) =
      A.C (B ((toggle F X).symm x)) := by
  have h : ∀ y ∈ X.map e, y ∈ Set.range e :=
    fun y t => let ⟨i,_,v⟩ := List.mem_map.mp t; ⟨i,v⟩
  rw [rootFlip,LinearEquiv.trans_apply,pairing_apply,marking r.unique r.outside h u,
    inverse,inverse,← List.map_reverse,turn_embed]
  exact r.exact _

theorem Route.one (r : Route e A B K W P) (X : List I) :
    vac (rootFlip K (X.map e ++ W.reverse) 1) =
      vac (A.C (B ((toggle F X).symm 1))) := by
  have f := r.apply X (x:=1) (by rw [map_one];exact .unit)
  rw [map_one] at f
  rw [← f,vac_push]

theorem Route.two (r : Route e A B K W P) (X : List I) (i j : I) :
    vac (rootFlip K (X.map e ++ W.reverse) (basisElt F (e i) * basisElt F (e j))) =
      vac (A.C (B ((toggle F X).symm (basisElt F i * basisElt F j)))) := by
  have f := r.apply X (x:=basisElt F i * basisElt F j) (by
    rw [map_mul,into,into]
    have h := ((OnAxes.unit (F:=F) (S:=Set.range e)).left (Set.mem_range_self j)).left (Set.mem_range_self i)
    rwa [mul_one] at h)
  rw [map_mul,into,into] at f
  rw [← f,vac_push]

theorem Route.read (r : Route e A B K W P) (X : List I) (i : I) (g : Dual F (I → F)) :
    signal K (X.map e ++ W.reverse) (g.comp P) (e i) =
      vac (cut g (A.C (B ((toggle F X).symm (basisElt F i))))) := by
  have f := r.apply X (x:=basisElt F i) (by
    rw [into]
    have h := (OnAxes.unit (F:=F) (S:=Set.range e)).left (Set.mem_range_self i)
    rwa [mul_one] at h)
  rw [into] at f
  rw [← f,cut_push,vac_push]
  rfl

/-! The auxiliary positions need not form a nonsingular block on their own. Pivot them together with the selected real support and restrict to the real coordinates. -/
theorem Route.principal (r : Route e (forestForm A C) B K W P) {α : Structure I}
    {π σ q : I → ℤ} {γ ξ : ℤ} (h : Spin C) (h₁ : C 1 = 1)
    (c : Restored α L π σ p γ ξ A (B.trans C) X q Z) :
    (X.map e ++ W.reverse).Nodup ∧ Regular (corner (physical K) (X.map e ++ W.reverse)) ∧
      ∀ R : Matrix J J F, Principal (X.map e ++ W.reverse) (physical K) R →
        R.submatrix e e = physical Z := by
  have n := r.nodup c.nodup
  have o := r.one X
  rw [← forestForm_vac A h h₁] at o
  have nz := o.trans_ne c.nonzero
  refine ⟨n,(criterion n).mp nz,?_⟩
  intro R v
  have eq := v.unique ((Spin.equation n nz).principal (K.table_alt _))
  rw [eq]
  ext i j
  change (form (rootFlip K (X.map e ++ W.reverse))).val (axis F (e i)) (axis F (e j)) =
    Z.val (axis F i) (axis F j)
  have d := r.two X i j
  rw [← forestForm_vac A h h₁] at d
  have e₀ := c.equation (basisElt F i * basisElt F j)
  rw [form_apply,o,d]
  change vac (A.C ((B.trans C) _)) / vac (A.C ((B.trans C) _)) = _
  rw [e₀,mul_div_cancel_right₀ _ c.nonzero]
  rw [basisElt,basisElt,Z.expand]
  simp [CliffordAlgebra.contractLeft_ι]

/-! An odd kernel on the marked axes determines a true pivot column, including all unselected ordinary coordinates. -/
section

def Trial (e : I ↪ J) (S : Set I) (B : Op) (j : I) (X : List I)
    (K : Form F (J → F)) (W : List J) (g : Dual F (J → F)) :=
  ∀ i ∈ S, firstVec (B ((toggle F X).symm (basisElt F i))) j = signal K W g (e i)

variable {Y : List I} {k : I} {g : Dual F (J → F)}

theorem Trial.kernel (r : Trial e S B j X K W g)
    (u : W.Nodup) (v : Boundary j Y k)
    (h : Spin B) (nz₀ : vac (pivot B X Y 1) ≠ 0)
    (m : Remote (pivot B X Y) S) (loc : k ∈ S) :
    KernelLine (oddMatrix K W g) (oddVector K W g) ∧
      ∀ z, oddMatrix K W g *ᵥ z = 0 → z ≠ 0 →
        ∃ d : F, d ≠ 0 ∧ ∀ i ∈ S, raised K W g z (e i) = d * outCol (pivot B X Y) k i := by
  obtain ⟨c,nc,a⟩ := v.read (F:=F)
  let N := pivot B X Y
  let d := (vac (N 1))⁻¹*c
  have nd : d ≠ 0 := mul_ne_zero (inv_ne_zero nz₀) nc
  have val (i) (t : i ∈ S) : outCol N k i = d * signal K W g (e i) := by
    change (vac (N 1))⁻¹ * firstVec (toggle F Y (B ((toggle F X).symm (basisElt F i)))) k =
      (_*c) * signal K W g (e i)
    rw [a,r _ t,mul_assoc]
  have nz : signal K W g ≠ 0 := by
    intro z
    apply col_ne (pivot_spin h X Y) nz₀ k
    ext i
    by_cases t : i ∈ S
    · change outCol N k i = 0
      rw [val _ t,z,Pi.zero_apply,mul_zero]
    exact m.column t loc
  obtain ⟨q,w⟩ := line u nz
  refine ⟨q,?_⟩
  intro z t y
  obtain ⟨s,p,b⟩ := w z t y
  refine ⟨s/d,div_ne_zero p nd,?_⟩
  intro i l
  change raised K W g z (e i) = _ * outCol N k i
  rw [b,Pi.smul_apply,smul_eq_mul,val _ l,← mul_assoc,div_mul_cancel₀ _ nd]

theorem Route.pushed (r : Route e A B K W P) (X : List I) (j : I)
    (M : (I → F) ≃ₗ[F] (I → F)) (S : Set I) :
    Trial e S (B.trans (assembled A M)) j X K (X.map e ++ W.reverse) ((oldCol M j).comp P) := by
  intro i _
  rw [r.read]
  change firstVec (push M.toLinearMap _) j = _
  rw [first_push]
  exact eval_first (oldCol M j) _

end

/-! Each hidden cell reserves distinct incoming and outgoing slots. The family of mandatory positions is recorded in chronological order. -/
section
variable {V₀ : Type} {g h : V₀} {l : List V₀}

section

structure Slots (V₀ : Type) (e : I ↪ J) where
  src : V₀ ↪ J
  dst : V₀ ↪ J
  newSrc : ∀ g, src g ∉ Set.range e
  newDst : ∀ g, dst g ∉ Set.range e
  apart : ∀ g h, src g ≠ dst h

namespace Slots
variable (q : Slots V₀ e)

def positions : List V₀ → List J
  | [] => []
  | g::l => positions l ++ [q.dst g] ++ [q.src g]

theorem contains {y : J} :
    y ∈ q.positions l ↔ ∃ g ∈ l, y = q.dst g ∨ y = q.src g := by
  induction l with
  | nil => simp [positions]
  | cons g l ih =>
    simp only [positions,List.mem_append,ih,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ((⟨t,d,u⟩|rfl)|rfl)
      · exact ⟨t,.inr d,u⟩
      · exact ⟨g,.inl rfl,.inl rfl⟩
      · exact ⟨g,.inl rfl,.inr rfl⟩
    · rintro ⟨t,rfl|d,u⟩
      · exact u.elim (fun a => .inl (.inr a)) Or.inr
      · exact .inl (.inl ⟨t,d,u⟩)

theorem vacant (u : g ∉ l) : q.src g ∉ q.positions l ∧ q.dst g ∉ q.positions l := by
  constructor
  · intro a
    obtain ⟨h,d,v⟩ := q.contains.mp a
    exact v.elim (q.apart g h) (fun e => u (q.src.injective e ▸ d))
  · intro a
    obtain ⟨h,d,v⟩ := q.contains.mp a
    exact v.elim (fun e => u (q.dst.injective e ▸ d)) (fun e => q.apart h g e.symm)

end Slots

end

/-! Serial processing composes the two test maps and pulls the later form back through the earlier map. -/
namespace Part

def blank (F J : Type) [Field F] : Part F J := ⟨LinearMap.id,⟨0,fun _ => rfl⟩⟩

def serial (R T : Part F J) : Part F J := ⟨T.transfer.comp R.transfer,R.add T.contact⟩

def series (Q : V₀ → Part F J) : List V₀ → Part F J
  | [] => blank F J
  | g::l => (Q g).serial (series Q l)

theorem serial_add (R T : Part F J) (K : Form F (J → F)) :
    (R.serial T).add K = R.add (T.add K) := by
  apply form_ext
  intro i j
  simp only [serial,add,Form.plus,Form.pull,LinearMap.add_apply,LinearMap.coe_mk,
    LinearMap.comp_apply,AddHom.coe_mk]
  abel

theorem blank_add (K : Form F (J → F)) : (blank F J).add K = K := by
  apply form_ext
  intro i j
  change (0:F) + K.val (axis F i) (axis F j) = _
  rw [zero_add]

theorem series_nil (Q : V₀ → Part F J) (K : Form F (J → F)) :
    (series Q []).add K = K := blank_add K

theorem series_cons (Q : V₀ → Part F J) (g : V₀) (l : List V₀) (K : Form F (J → F)) :
    (series Q (g::l)).add K = (Q g).add ((series Q l).add K) := serial_add _ _ _

end Part

end

end NR53.Wedge.Spin.Deferred.Circuit
