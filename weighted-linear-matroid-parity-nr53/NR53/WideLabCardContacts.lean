import NR53.WideLabClassesDeck
import NR53.DeckDirectory

/-! D.3. There are two names for a current pin. The first copy supplies a private direction. The second copy is the fixed pin. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew Substitute Substitute.Pool Cofactor NR53.Wedge.Recover
open NR53.Recovery NR53.Recovery.Deck
variable {F V : Type} [Field F] [Fintype V] [DecidableEq V] {x : Deck}
  {N j k : ℕ} {b : Bool} {f : V × Bool → ℕ} {μ : Mem (Body F (Fin N) V)}
  {P : V → IDs → FamilyOut F (Fin N)} {h : V → Fin N}
  {A : Form F (Fin N → F)} {g : Bool → Child F IDs} {i : V}
  {p s : V → Fin N → ℤ} {L : V → Set (Fin N)} {D : Grid F}
namespace Blocks

section

abbrev Directory := ℕ × Mem Bool × Mem ℕ × Mem Bool × Mem Bool

variable (c : Directory)

def root : Mem Bool := c.2.1
def boss : Mem ℕ := c.2.2.1
def eligible : Mem Bool := c.2.2.2.1
def rowAt : Mem Bool := c.2.2.2.2

def main (k : ℕ) := if k < c.1 then k else k - c.1
def special (k : ℕ) := decide (k < c.1) && root c k
def color (k : ℕ) := if special c k then !rowAt c k else rowAt c (main c k)

def card (k : ℕ) : NR53.Recovery.Card :=
  ((root c (main c k),color c k,decide (k < c.1) && eligible c k),
    boss c (main c k),0,false,k)

def deck : Deck :=
  (c.1+c.1,tab ((false,false,false),0,0,false,0) (c.1+c.1) (card c))

def mark (h : V → Fin N) (a : V × Bool) :=
  if a.2 then (h a.1).val else N+(h a.1).val

def matrix (D : Grid F) : Grid F := fun i j =>
  if special c i then
    if c.1+i = j then -1 else 0
  else if special c j then
    if c.1+j = i then 1 else 0
  else D (main c i) (main c j)

variable {c}

structure Layout (c : Directory) (h : V → Fin N) (L : V → Set (Fin N))
    (p s : V → Fin N → ℤ) : Prop where
  length : c.1 = N
  inj : Function.Injective h
  used : ∀ a : Fin N, root c a.val = true ↔ ∃ i, h i = a
  pin : ∀ i, h i ∈ L i
  side : ∀ i, ∀ a ∈ L i, p i a = p i (h i) → s i a = s i (h i) →
    a ≠ h i → rowAt c a.val = !rowAt c (h i).val
  block : ∀ (i : V) (a : Fin N), eligible c a.val = true ∧ boss c a.val = (h i).val ↔
    a ∈ L i ∧ p i a = p i (h i) ∧ s i a = s i (h i)

end

/-! D.3. Single-card lookup laws used by both passes. -/
section
variable {c : Directory} {a : Fin N}

section

theorem at_card (d : k < (deck c).1) :
    (deck c).2 k = card c k := tab_in _ _ d

theorem fields (d : k < (deck c).1) :
    (deck c).used k = root c (main c k) ∧ (deck c).row k = color c k ∧
      (deck c).flex k = (decide (k < c.1) && eligible c k) ∧
      (deck c).owner k = boss c (main c k) ∧ (deck c).grade k = 0 ∧
      (deck c).bypass k = false ∧ (deck c).num k = k := by
  simp [Deck.used,Deck.row,Deck.flex,Deck.owner,Deck.grade,Deck.bypass,Deck.num,
    at_card d,card]

theorem main_lt (d : k < (deck c).1) : main c k < c.1 := by
  change k < c.1+c.1 at d
  unfold main;split <;> omega

namespace Layout
variable (w : Layout c h L p s)
include w

theorem dim : (deck c).1 = N+N := by change c.1+c.1 = _;rw [w.length]

theorem mem (a : Fin N) : a.val < (deck c).1 := by rw [w.dim];omega

theorem main_at (a : Fin N) : main c a.val = a.val := by
  rw [main,w.length,ite_eq_left a.isLt]

theorem main_copy (a : Fin N) : main c (N+a.val) = a.val := by
  rw [main,w.length,ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem owner (i : V) :
    eligible c (h i).val = true ∧ boss c (h i).val = (h i).val :=
  (w.block i _).mpr ⟨w.pin i,rfl,rfl⟩

theorem named (i : V) : root c (h i).val = true :=
  (w.used _).mpr ⟨i,rfl⟩

theorem special_at (i : V) : special c (h i).val = true := by
  simp [special,w.length,w.named,(h i).isLt]

theorem unspecial (i : V) : special c (N+(h i).val) = false := by
  simp [special,w.length,show ¬N+(h i).val < N by omega]

theorem at_pin (i : V) :
    (deck c).flex (h i).val = true ∧
      (deck c).owner (h i).val = (h i).val ∧
      (deck c).row (h i).val = !rowAt c (h i).val := by
  obtain ⟨_,r,f,t,_⟩ := fields (w.mem (h i))
  rw [r,f,t,w.main_at,color,w.special_at,(w.owner i).1,(w.owner i).2,w.length]
  simp [(h i).isLt]

end Layout

end

/-! D.3. Both copies of each pivot occur exactly once among the two lists of selected names. -/
namespace Layout
variable (w : Layout c h L p s)

include w

theorem labels : Deck.Names (deck c) (mark h) := by
  have u (i : V × Bool) : mark h i < (deck c).1 := by
    obtain ⟨i,b⟩ := i
    rw [w.dim]
    cases b <;> simp [mark]; omega
  constructor
  · rintro ⟨i,b⟩ ⟨j,d⟩ e
    cases b <;> cases d <;> simp only [mark,ite_false,ite_true,Bool.false_eq_true] at e
    · exact congrArg (fun i => (i,false)) (w.inj (Fin.ext (Nat.add_left_cancel e)))
    · omega
    · omega
    · exact congrArg (fun i => (i,true)) (w.inj (Fin.ext e))
  · exact u
  · rintro ⟨i,b⟩
    rw [(fields (u (i,b))).1]
    cases b <;> simp [mark,w.main_at,w.main_copy,w.named]
  intro k v d
  rw [(fields v).1] at d
  let a : Fin N := ⟨_,(main_lt v).trans_eq w.length⟩
  obtain ⟨i,t⟩ := (w.used a).mp d
  by_cases g : k < N
  · refine ⟨(i,true),?_⟩
    simp [mark,t,a,main,w.length,g]
  refine ⟨(i,false),?_⟩
  simp [mark,t,a,main,w.length,g,Nat.add_sub_of_le (le_of_not_gt g)]

theorem site (i : V) (a : Bool) : (deck c).flex (mark h (i,a)) = a := by
  rw [(fields (w.labels.bound _)).2.2.1]
  cases a
  · simp [mark,w.length,show ¬N+(h i).val < N by omega]
  simp [mark,w.length,(w.owner i).1,(h i).isLt]

theorem unique : Deck.Distinct (deck c) := by
  intro i t j u a b v z e
  obtain ⟨⟨k,l⟩,rfl⟩ := w.labels.cover i t a
  obtain ⟨⟨k',l'⟩,rfl⟩ := w.labels.cover j u b
  rw [w.site] at v z
  subst l;subst l'
  change (deck c).owner (h k).val = (deck c).owner (h k').val at e
  rw [(w.at_pin k).2.1,(w.at_pin k').2.1] at e
  exact e

end Layout

/-! D.3. Interpret each ordinary name in the direct sum of physical axes and private slots. -/
section

open Classical in
def slotPart (F : Type) [Field F] (c : Directory) (h : V → Fin N) (k : ℕ) : V × Bool → F :=
  if e : ∃ i, (h i).val = main c k then axis F (e.choose,decide (k < c.1)) else 0

def realPart (F : Type) [Field F] (N : ℕ) (c : Directory) (k : ℕ) : Fin N → F :=
  if special c k then 0 else if e : main c k < N then axis F ⟨_,e⟩ else 0

def vectors (F : Type) [Field F] (c : Directory) (h : V → Fin N) :
    Mem (Body F (Fin N) V) := fun k => (realPart F N c k,slotPart F c h k)

namespace Layout
variable (w : Layout c h L p s)
include w

theorem slot (F : Type) [Field F] (d : (h i).val = main c k) :
    slotPart F c h k = axis F (i,decide (k < c.1)) := by
  have a : ∃ i, (h i).val = main c k := ⟨i,d⟩
  rw [slotPart,dite_eq_left a,w.inj (Fin.ext (a.choose_spec.trans d.symm))]

theorem non_slot (F : Type) [Field F] (d : root c (main c k) = false) :
    slotPart F c h k = 0 := by
  rw [slotPart,dite_eq_right]
  rintro ⟨i,r⟩
  rw [← r,w.named] at d
  contradiction

theorem other (d : eligible c a.val = true ∧ boss c a.val = (h i).val) (v : a ≠ h i) :
    root c a.val = false := by
  by_contra e
  obtain ⟨j,t⟩ := (w.used a).mp (Bool.eq_true_of_not_eq_false e)
  subst a
  exact v (Fin.ext ((w.owner j).2.symm.trans d.2))

theorem actual (F : Type) [Field F] (i : V) :
    vectors F c h (N+(h i).val) = (axis F (h i),axis F (i,false)) := by
  rw [vectors,w.slot F (w.main_copy (h i)).symm,realPart,w.unspecial]
  simp [w.length,w.main_copy,show ¬N+(h i).val < N by omega,(h i).isLt]

theorem special_vector (F : Type) [Field F] (i : V) :
    vectors F c h (h i).val = token F (Fin N) i := by
  rw [vectors,w.slot F (w.main_at (h i)).symm,realPart,w.special_at]
  simp [token,w.length,(h i).isLt]

end Layout

end

/-! D.3. The physically stored signs and owners give exactly the candidates in the current price and side block. -/
namespace Layout
variable (w : Layout c h L p s)

include w

theorem color_of (d : eligible c a.val = true ∧ boss c a.val = (h i).val) :
    color c a.val = !rowAt c (h i).val := by
  by_cases q : a = h i
  · rw [q,color,w.special_at,ite_eq_left rfl]
  obtain ⟨u,v,y⟩ := (w.block i a).mp d
  have m : special c a.val = false := by simp [special,w.other d q]
  rw [color,m,w.main_at]
  exact w.side i a u v y q

theorem fits (i : V) (k : ℕ) :
    (k < (deck c).1 ∧ (deck c).fits (mark h (i,true)) k = true) ↔
      ∃ a : Fin N, k = a.val ∧ a ∈ L i ∧ p i a = p i (h i) ∧ s i a = s i (h i) := by
  obtain ⟨e,t,u⟩ := w.at_pin i
  change (k < _ ∧ (deck c).fits (h i).val k = true) ↔ _
  rw [Deck.fits_iff,e,t,u]
  constructor
  · rintro ⟨b,_,f,_,v,_⟩
    obtain ⟨_,_,r,g,_⟩ := fields b
    rw [r,Bool.and_eq_true_iff,decide_eq_true_eq] at f
    rw [g,main,ite_eq_left f.1] at v
    let a : Fin N := ⟨k,f.1.trans_eq w.length⟩
    exact ⟨a,rfl,(w.block i a).mp ⟨f.2,v.symm⟩⟩
  rintro ⟨a,rfl,m⟩
  have d := (w.block i a).mpr m
  obtain ⟨_,r,f,t,g,_⟩ := fields (w.mem a)
  rw [r,f,t,g,w.color_of d,w.main_at,d.2,(fields (w.mem (h i))).2.2.2.2.1]
  simp [w.length,a.isLt,d.1,w.mem]

end Layout

/-! D.3. The two-array directory realizes all data required by the simultaneous replacement test. -/
theorem project_axis (F : Type) [Field F] (h : V → Fin N) (i : V) :
    projectAt h i (axis F (h i)) = token F (Fin N) i := by
  change axis F (h i) (h i) • token F (Fin N) i +
    inject (erasePin (h i) (axis F (h i))) = _
  rw [erase_pin]
  simp [axis]

theorem project_other (F : Type) [Field F] (d : a ≠ h i) :
    projectAt h i (axis F a) = (axis F a,0) := by
  change axis F a (h i) • token F (Fin N) i + inject (erasePin (h i) (axis F a)) = _
  rw [erase_pin,show axis F a (h i) = 0 by simp [axis,Ne.symm d],zero_smul,zero_smul,
    sub_zero,zero_add]
  rfl

theorem Layout.contents (w : Layout c h L p s) (F : Type) [Field F] :
    Contents (deck c) h L p s (mark h) (vectors F c h) := by
  refine ⟨w.labels,w.site,w.pin,fun _ => rfl,fun i => (fields (w.labels.bound _)).2.2.2.2.2.1,
    w.actual F,w.fits,?_⟩
  intro i a q t y
  by_cases e : a = h i
  · rw [e,w.special_vector,project_axis]
  have b := w.other ((w.block i a).mpr ⟨q,t,y⟩) e
  have r : root c (main c a.val) = false := by rw [w.main_at,b]
  rw [vectors,w.non_slot F r,realPart,project_other F e]
  simp [special,b,w.main_at,a.isLt]

/-! D.3. A private variable at a pivot can pair only with its fixed copy, with the sign of a variable preceding a pin. -/
namespace Layout
variable (w : Layout c h L p s)

section

include w

theorem is_pin (a : special c j = true) : ∃ i, (h i).val = j := by
  obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp a
  have t : j < N := (of_decide_eq_true d).trans_eq w.length
  obtain ⟨i,b⟩ := (w.used ⟨j,t⟩).mp e
  exact ⟨i,congrArg Fin.val b⟩

theorem has_slot (z : k < (deck c).1) (a : root c (main c k) = true) :
    ∃ i, (h i).val = main c k := by
  obtain ⟨i,b⟩ := (w.used ⟨_,(main_lt z).trans_eq w.length⟩).mp a
  exact ⟨i,congrArg Fin.val b⟩

theorem token_left (A : Form F (Fin N → F)) (i : V) (z : k < (deck c).1) :
    (Recover.cross A).val (token F (Fin N) i) (vectors F c h k) =
      if c.1+(h i).val = k then -1 else 0 := by
  change (matrixForm (slots_alt (fun _ : V => (1:F)))).val (axis F (i,true))
    (slotPart F c h k) + A.val 0 (realPart F N c k) = _
  rw [map_zero,LinearMap.zero_apply,add_zero]
  by_cases q : c.1+(h i).val = k
  · subst k
    have v : main c (c.1+(h i).val) = (h i).val := by simp [main,show ¬c.1+(h i).val<c.1 by omega]
    rw [w.slot F v.symm,matrix_at]
    simp [slots,show ¬c.1+(h i).val<c.1 by omega]
  rw [ite_eq_right q]
  cases e : root c (main c k) with
  | false => rw [w.non_slot F e,map_zero]
  | true =>
    obtain ⟨m,t⟩ := w.has_slot z e
    rw [w.slot F t,matrix_at]
    by_cases d : k < c.1
    · simp [slots,d]
    have a : i ≠ m := by
      intro r
      subst m
      rw [main,ite_eq_right d] at t
      omega
    simp [slots,a]

end

/-! D.3. All unmarked positions carry ordinary contacts from the unpaired exterior form. -/
section

include w

theorem fixed_slot (F : Type) [Field F] (z : k < (deck c).1) (u : special c k = false) :
    slotPart F c h k = 0 ∨ ∃ i, slotPart F c h k = axis F (i,false) := by
  cases e : root c (main c k) with
  | false => exact .inl (w.non_slot F e)
  | true =>
    have d : ¬ k < c.1 := by
      intro d
      rw [main,ite_eq_left d] at e
      simp [special,d,e] at u
    obtain ⟨i,v⟩ := w.has_slot z e
    right;refine ⟨i,?_⟩
    rw [w.slot F v,decide_eq_false d]

def realIndex (w : Layout c h L p s) (z : k < (deck c).1) : Fin N :=
  ⟨_,(main_lt z).trans_eq w.length⟩

theorem plain (A : Form F (Fin N → F)) (t : j < (deck c).1) (z : k < (deck c).1)
    (a : special c j = false) (b : special c k = false) :
    (Recover.cross A).val (vectors F c h j) (vectors F c h k) =
      A.val (axis F (w.realIndex t)) (axis F (w.realIndex z)) := by
  change (matrixForm (slots_alt (fun _ : V => (1:F)))).val (slotPart F c h j)
    (slotPart F c h k) + A.val (realPart F N c j) (realPart F N c k) = _
  rw [realPart,realPart,ite_eq_right (by simp [a]),ite_eq_right (by simp [b]),
    dite_eq_left ((main_lt t).trans_eq w.length),dite_eq_left ((main_lt z).trans_eq w.length)]
  conv_rhs => rw [← zero_add (A.val (axis F (w.realIndex t)) (axis F (w.realIndex z)))]
  congr 1
  rcases w.fixed_slot F t a with g|⟨i,g⟩
  · rw [g,map_zero,LinearMap.zero_apply]
  rcases w.fixed_slot F z b with l|⟨i',l⟩
  · rw [l,map_zero]
  rw [g,l,matrix_at]
  simp [slots]

end

end Layout

/-! D.3. Signs of the contacts between the two copies and agreement with the original bipartite rectangular table. -/
section

structure Outside (c : Directory) (A : Form F (Fin N → F)) (D : Grid F) : Prop where
  colors : ∀ i j : Fin N, rowAt c i.val = rowAt c j.val → A.val (axis F i) (axis F j) = 0
  entries : ∀ i j : Fin N, rowAt c i.val = true → rowAt c j.val = false →
    D i.val j.val = A.val (axis F i) (axis F j)

theorem opposite (d : special c j = true) : color c j ≠ color c (c.1+j) := by
  have u : ¬ c.1+j < c.1 := by omega
  have t : special c (c.1+j) = false := by simp [special,u]
  rw [color,color,d,t]
  simp [main,u]

namespace Layout
variable (w : Layout c h L p s) (o : Outside c A D)
include w o

theorem same (t : j < (deck c).1) (z : k < (deck c).1) (e : color c j = color c k) :
    (Recover.cross A).val (vectors F c h j) (vectors F c h k) = 0 := by
  cases a : special c j with
  | true =>
    obtain ⟨i,rfl⟩ := w.is_pin a
    rw [w.special_vector,w.token_left A _ z,ite_eq_right]
    exact fun r => opposite a (e.trans (congrArg (color c) r.symm))
  | false =>
    cases b : special c k with
    | true =>
      obtain ⟨i,rfl⟩ := w.is_pin b
      rw [Form.skew,w.special_vector,w.token_left A _ t,ite_eq_right,neg_zero]
      exact fun r => opposite b (e.symm.trans (congrArg (color c) r.symm))
    | false =>
      rw [w.plain A t z a b]
      apply o.colors
      rw [color,color,a,b] at e
      exact e

theorem across (t : j < (deck c).1) (z : k < (deck c).1) (l : color c j = true)
    (r : color c k = false) :
    matrix c D j k = (Recover.cross A).val (vectors F c h j) (vectors F c h k) := by
  rw [matrix]
  cases a : special c j with
  | true =>
    obtain ⟨i,rfl⟩ := w.is_pin a
    rw [ite_eq_left rfl,w.special_vector,w.token_left A _ z]
  | false =>
    cases b : special c k with
    | true =>
      obtain ⟨i,rfl⟩ := w.is_pin b
      rw [Form.skew,w.special_vector,w.token_left A _ t]
      simp only [Bool.false_eq_true,ite_false,ite_true]
      split <;> simp
    | false =>
      rw [w.plain A t z a b]
      rw [color,a] at l
      rw [color,b] at r
      exact o.entries (w.realIndex t) (w.realIndex z) l r

end Layout

end

end

end Blocks

end NR53.Wedge.Spin.Deferred
