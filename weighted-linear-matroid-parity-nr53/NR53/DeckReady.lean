import NR53.DeckDirectory
import NR53.PoolTable
import NR53.DeckCells
import NR53.PoolMask
import NR53.Deck
import NR53.SpinPrice

/-! The incoming state is the actual selected axis, never a nontrivial linear combination. Each flexible slot has precisely one copy of that axis. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute
variable {F : Type} [Field F]
namespace Deck

section
variable {x : Deck} {b : Bool} {i k j u : ℕ}
open Pool Skew Wedge Wedge.Recover

section
variable {N : ℕ} {p s : Fin N → ℤ} {h : Fin N} {L : Set (Fin N)}
  {w v : ℤ} {Z : Type} [AddCommGroup Z] [Module F Z]
  {U : Mem Z} {q : (Fin N → F) →ₗ[F] Z}

section
variable (F)

theorem exact_tail (a : j < x.n b) (d : i < x.1)
    (g : x.fits (x.atSlot b j) i = true) :
    ∃! k : Fin (x.pool b F).t, (x.pool b F).real j k.val ∧ (x.pool b F).pos k.val = i := by
  obtain ⟨u,s,t,r,l⟩ := in_tail a d g
  refine ⟨⟨u,t⟩,⟨(real F t).mpr ⟨s,r⟩,(position F t).trans l⟩,?_⟩
  rintro k ⟨h,e⟩
  have z : k.val < x.t b := k.isLt
  obtain ⟨m,n⟩ := (real F z).mp h
  exact Fin.ext (unique_tail m z s t (n.trans r.symm) ((position F z).symm.trans (e.trans l.symm)))

variable {F}

theorem first_real (d : k < x.t b) (r : (x.pool b F).real j k) :
    (x.pool b F).start k = if x.pos b k = x.atSlot b j then 1 else 0 := by
  obtain ⟨m,rfl⟩ := (real F d).mp r
  simp [start F d,first,not_lt_of_ge m]

variable (F)

theorem first_head (d : j < x.n b) :
    (x.pool b F).start j = if x.active b j then 0 else 1 := by
  rw [start F (d.trans_le (wide F x b))]
  cases e : x.active b j <;> simp [first,d,e]

theorem first_var (d : j < x.n b) (r : x.active b j = true) :
    ∃ y, Same (x.pool b F) j (x.pool b F).start ((x.pool b F).send j 0 y) := by
  let y := fun i => if i=x.atSlot b j then (1:F) else 0
  refine ⟨y,?_⟩
  intro i h o₁
  have z : i < x.t b := h
  rw [send,tab_in _ _ h]
  by_cases g : i < x.n b
  · rw [o F z,head_slot g] at o₁
    subst i
    simp [first_head F d,r]
  have a : i ≠ j := by omega
  have t : (x.pool b F).real j i := ⟨le_of_not_gt g,o₁⟩
  rw [first_real z t,ite_eq_right a,ite_eq_right (show ¬i < (x.pool b F).n from g),position F z]

end

/-! Identify the linear combinations represented by the incoming arrays before any substitutions, distinguishing a mandatory position from a variable. -/
theorem locked (d : j < x.n b) (a : x.active b j ≠ true) (U : Mem Z) :
    Projects (x.pool b F) U j (x.pool b F).start (U j) := by
  apply fixed_coordinate (d.trans_le (wide F x b))
    ((o F (d.trans_le (wide F x b))).trans (head_slot d)) (by simp [first_head F d,a])
  intro k z l e
  rw [o F z] at l
  by_cases g : k < x.n b
  · exact False.elim (e ((head_slot g).symm.trans l))
  have v := (fits_iff.mp (read_tail (le_of_not_gt g) z).2.2).1
  rw [l] at v
  exact False.elim (a v)

theorem moving (d : j < x.n b) (a : x.active b j = true) (U : Mem Z) :
    ∃ k, x.n b ≤ k ∧ k < x.t b ∧ x.pos b k = x.atSlot b j ∧
      Projects (x.pool b F) U j (x.pool b F).start (U k) := by
  have r := in_tail d (taken d).1 (fits_iff.mpr ⟨a,a,rfl,rfl,rfl⟩)
  obtain ⟨k,l,t,e,y⟩ := r
  have m := (real F t).mpr ⟨l,e⟩
  refine ⟨k,l,t,y,fixed_coordinate t m.2 (by simp [first_real t m,y]) ?_ U⟩
  intro i p g f
  rw [o F p] at g
  by_cases s : i < x.n b
  · rw [head_slot s] at g
    subst i
    simp [first_head F d,a]
  have z : x.pos b i ≠ x.atSlot b j := fun h =>
    f (unique_tail (le_of_not_gt s) p l t (g.trans e.symm) (h.trans y.symm))
  exact (first_real p ((real F p).mpr ⟨le_of_not_gt s,g⟩)).trans (ite_eq_right z)

/-! Compile the geometric eligibility test into the full band, not just the chosen basis. The default scalar slot is kept even when its coefficient must vanish. -/
structure Class (x : Deck) (i : ℕ) (p s : Fin N → ℤ) (h : Fin N)
    (L : Set (Fin N)) (w v : ℤ) : Prop where
  flex : x.flex i = true
  free : x.bypass i = true ↔ p h + w = 0 ∧ s h + v = 0
  fits : ∀ k : ℕ, (k < x.1 ∧ x.fits i k = true) ↔
    ∃ a : Fin N, k = a.val ∧ a ∈ L ∧ a ≠ h ∧ p a = w ∧ s a = v

theorem Class.band (c : Class x (x.atSlot b j) p s h L w v) (d : j < x.n b) :
    Band (x.pool b F) j p s h L w v := by
  have u (k) (z : k < x.t b) (g : (x.pool b F).real j k) :=
    (c.fits (x.pos b k)).mp ⟨(address_ok z).1,origin F z g⟩
  refine ⟨⟨d,wide F x b,fun k g => ?_,fun k z g => ?_⟩,
    (allowed F d).trans c.flex,by rw [empty F d]; exact c.free,?_,first_var F d c.flex⟩
  · exact (o F (g.trans_le (wide F x b))).trans (head_slot g)
  · obtain ⟨a,r,_⟩ := u _ z g
    exact ((position F z).trans r).trans_lt a.isLt
  intro k z g i e
  obtain ⟨a,r,t⟩ := u _ z g
  have f : a=i := Fin.ext (r.symm.trans ((position F z).symm.trans e))
  exact f ▸ t

theorem Class.coordinates (c : Class x (x.atSlot b j) p s h L w v) (d : j < x.n b)
    (m : ∀ k < x.t b, x.n b ≤ k → ∀ a : Fin N, x.pos b k = a.val → U k = q (axis F a)) :
    Coordinates (x.pool b F) U j q p s h L w v := by
  refine ⟨c.band d,?_,?_⟩
  · intro i z g u f
    obtain ⟨a,t⟩ := (c.fits i.val).mpr ⟨i,rfl,z,g,u,f⟩
    exact exact_tail F d a t
  intro k z g a t
  exact m k z g.1 a ((position F z).symm.trans t)

end

/-! Every filled entry has the required sign. All contacts on the same side are zero, including between a variable and a fixed pin on that side. -/
section
variable {Z : Type} [AddCommGroup Z] [Module F Z]
    {B : Form F Z} {D : Grid F} {μ τ : Mem Z}

namespace Physical
variable (p : Physical x D B μ τ)

include p

theorem same_side (a : i < x.t b) (d : j < x.t b) :
    B.val (x.axisAt b μ τ i) (x.axisAt b μ τ j) = 0 := by
  obtain ⟨s,r⟩ := address_ok a
  obtain ⟨l,t⟩ := address_ok d
  rw [axis_eq F μ τ a,axis_eq F μ τ d]
  split_ifs with u v v
  · exact p.both _ s (edge a u).1 (edge a u).2 _ l (edge d v).1 (edge d v).2
  · rw [p.unit _ s (edge a u).1 (edge a u).2 _ l,
      ite_eq_right (p.same _ s (edge a u).1 (edge a u).2 _ l (r.trans t.symm))]
  · rw [B.skew,p.unit _ l (edge d v).1 (edge d v).2 _ s,
      ite_eq_right (p.same _ l (edge d v).1 (edge d v).2 _ s (t.trans r.symm)),neg_zero]
  exact p.zero _ s _ l (present_at a) (present_at d) (r.trans t.symm)

theorem across (a : i < x.t true) (d : j < x.t false) :
    x.cell D (x.pool true F) (x.pool false F) i j =
      B.val (x.axisAt true μ τ i) (x.axisAt false μ τ j) := by
  obtain ⟨s,r⟩ := address_ok a
  obtain ⟨l,t⟩ := address_ok d
  rw [cell,position F a,position F d,axis_eq F μ τ a,axis_eq F μ τ d]
  by_cases u : scalar (x.pool true F) i = true
  · by_cases v : scalar (x.pool false F) j = true
    · simp [u,v,p.both _ s (edge a u).1 (edge a u).2 _ l (edge d v).1 (edge d v).2]
    simp [u,v,p.unit _ s (edge a u).1 (edge a u).2 _ l]
  by_cases v : scalar (x.pool false F) j = true
  · simp [u,v]
    rw [B.skew,p.unit _ l (edge d v).1 (edge d v).2 _ s]
    split <;> simp
  simp [u,v,p.grid _ s _ l (present_at a) (present_at d) r t]

theorem display : Display (x.pool true F) (x.pool false F)
    (x.axisAt true μ τ) (x.axisAt false μ τ) B (x.table D) := by
  refine ⟨?_,fun _ a _ b => p.same_side a b,fun _ a _ b => p.same_side a b⟩
  intro i a j d
  rw [table,rectangle_in _ a d]
  exact p.across a d

end Physical

/-! A slot interpretation common to the root and the two-gate calls. It suffices to supply the geometry of physical axes and the local child response, independently of the scans and the linear solver. -/
section
variable {K V : Type} {N : ℕ} {f : K → ℕ}
  {c : Channels F IDs V N} {M : Meaning F IDs V K Z}
  {q : (Fin N → F) →ₗ[F] Z} {g : Bool → Child F IDs}

structure Model (x : Deck) (f : K → ℕ) (μ τ : Mem Z) (q : (Fin N → F) →ₗ[F] Z)
    (c : Channels F IDs V N) (M : Meaning F IDs V K Z) : Prop where
  site : ∀ a, x.flex (f a) = true ↔ ∃ i, M.site i = a
  classOf : ∀ i, Class x (f (M.site i)) c.p c.s (c.pin i) (c.area i) (c.price i) (c.side i)
  axes : ∀ i : Fin N, x.flex i.val = true → i.val < x.1 → μ i.val = q (axis F i)
  fixed : ∀ a, x.flex (f a) ≠ true → ∀ u, M.vector u a = μ (f a)
  valid : ∀ i r, c.correct i r → M.actual i r
  delta : ∀ i u, M.actual i (u i) →
    M.vector u (M.site i) = (u i).1 • τ (f (M.site i)) + q (atN N (u i).2.1)

def Responds (x : Deck) (f : K → ℕ) (c : Channels F IDs V N)
    (M : Meaning F IDs V K Z) (g : Bool → Child F IDs) :=
  ∀ b j, j < x.n b → ∀ i, f (M.site i) = x.atSlot b j →
    c.member i noneChosen 0 0 1 1 ∧
    ∀ z, Query c.p c.s (c.pin i) (c.area i) (c.price i) (c.side i) (atN N z) →
      let r := g b j z
      c.correct i r ∧ atN N z ⬝ᵥ atN N r.2.1 = 1

theorem initial (d : j < x.n b) (μ τ : Mem Z) :
    Projects (x.pool b F) (x.axisAt b μ τ) j (x.pool b F).start (μ (x.atSlot b j)) := by
  by_cases a : x.active b j = true
  · obtain ⟨k,s,t,r,g⟩ := moving d a (x.axisAt b μ τ) (F:=F)
    rw [axisAt,ite_eq_right (not_lt_of_ge s),r] at g
    exact g
  have g := locked d a (x.axisAt b μ τ) (F:=F)
  rw [axisAt,ite_eq_left d,ite_eq_right a] at g
  exact g

theorem tail_axis (p : Model x f μ τ q c M) (d : k < x.t b) (s : x.n b ≤ k)
    (i : Fin N) (e : x.pos b k = i.val) :
    x.axisAt b μ τ k = q (axis F i) := by
  obtain ⟨_,a,r⟩ := read_tail s d
  have u := (fits_iff.mp r).2.1
  rw [e] at a u
  rw [axisAt,ite_eq_right (not_lt_of_ge s),e]
  exact p.axes i u a

/-! Use exact enumeration to discharge both kinds of slot obligation. The response hypothesis is confined to nonzero tests of exactly the required grade. -/
section
variable [DecidableEq F] (p : Model x f μ τ q c M) (r : Responds x f c M g)

section

include p r

theorem Model.permits {a : K} (d : j < x.n b) (l : f a = x.atSlot b j) :
    M.Allowed (x.pool b F) (x.axisAt b μ τ) noneChosen (g b) j a := by
  by_cases h : x.flex (f a) = true
  · obtain ⟨i,rfl⟩ := (p.site a).mp h
    have w := p.classOf i
    rw [l] at w
    obtain ⟨s,t⟩ := r b j d i l
    have v := w.coordinates (U:=x.axisAt b μ τ) (q:=q) d (fun _ h => tail_axis p h)
    have u : Service (x.pool b F) j (c.member i) c.p c.s (c.pin i) (c.area i)
        (c.price i) (c.side i) noneChosen (g b) := ⟨w.band d,s,t⟩
    refine Meaning.variable_ok v u (p.valid i) ?_
    intro z o₁
    have a₁ : x.active b j = true := by rw [active,← l]; exact h
    rw [p.delta i z o₁,axisAt,ite_eq_left d,ite_eq_left a₁,l]
  have v : x.active b j ≠ true := by rw [active,← l]; exact h
  refine Meaning.locked (fun t => v ((allowed F d).symm.trans t))
    (fun i e => h ((p.site a).mpr ⟨i,e⟩)) ?_
  intro z
  rw [p.fixed a h z,l]
  exact initial d μ τ

end

/-! Transport the array claims across the order chosen by the program, including the correspondence between mask-emitting slots and actual children. -/
section

include p r

namespace Model
variable (a : Names x f) (d : x.n false = x.n true)
include a d

theorem given : M.Given (x.pool true F) (x.pool false F)
    (x.axisAt true μ τ) (x.axisAt false μ τ) (a.combined d)
    noneChosen noneChosen (g true) (g false) :=
  ⟨d,fun i => p.permits r i.isLt (a.left d i),
    fun i => p.permits r (i.isLt.trans_eq d.symm) (a.right d i)⟩

omit r [DecidableEq F] in
theorem placed : M.Placed (x.pool true F) (x.pool false F) (a.combined d) := by
  constructor
  · intro i y
    apply (p.site _).mp
    exact (congrArg x.flex (a.left d i)).trans ((allowed F (b:=true) (x:=x) i.isLt).symm.trans y)
  intro i y
  apply (p.site _).mp
  exact (congrArg x.flex (a.right d i)).trans ((allowed F (i.isLt.trans_eq d.symm)).symm.trans y)

omit r p [DecidableEq F] in
theorem shown (μ τ : Mem Z) :
    Shows (x.pool true F) (x.pool false F) (x.axisAt true μ τ) (x.axisAt false μ τ)
      (a.combined d) (init (x.pool true F).start)
      (init (x.pool false F).start) (μ ∘ f) := by
  constructor
  · intro i
    rw [Function.comp_apply,a.left d i]
    exact initial i.isLt μ τ
  intro i
  rw [Function.comp_apply,a.right d i]
  exact initial (i.isLt.trans_eq d.symm) μ τ
end Model

end

end

end

end

end

/-! A nonzero determinant term injects each selected side into the other. Thus square shape need not be an additional input assumption. -/
section
variable {x : Deck} {b : Bool} {i k j : ℕ}
open Pool Skew Wedge Wedge.Recover
variable {Z : Type} [AddCommGroup Z] [Module F Z]
    {B : Form F Z} {D : Grid F} {μ τ : Mem Z}
variable {K : Type} [Fintype K] [DecidableEq K] {f : K → ℕ}
namespace Names
variable (u : Names x f) (p : Physical x D B μ τ) (r : Regular (B.table (μ ∘ f)))

include u p r

theorem compare (b : Bool) : x.n b ≤ x.n (!b) := by
  obtain ⟨σ,m⟩ := Spin.permutation ((Matrix.isUnit_iff_isUnit_det _).mp
    (regular_iff.mp r)).ne_zero
  have one (i : Fin (x.n b)) : x.row (f (σ (u.key b i))) = !b := by
    have g : x.row (f (σ (u.key b i))) ≠ b := by
      intro s
      exact m _ (p.zero _ (u.bound _) _ (u.bound _) (Or.inl (u.used _)) (Or.inl (u.used _)) (s.trans (u.side i).symm))
    cases b <;> simpa using g
  choose a t using fun i => u.contains_key (one i)
  have h : Function.Injective a := by
    intro i j e
    apply u.injective b
    apply σ.injective
    rw [← t i,← t j,e]
  simpa using Fintype.card_le_of_injective _ h

theorem square : x.n false = x.n true :=
  le_antisymm (u.compare p r false) (u.compare p r true)

theorem positive [Nonempty K] : 0 < x.n true := by
  let e := u.combined (u.square p r)
  obtain ⟨a⟩ := (inferInstance : Nonempty K)
  rcases e.symm a with i|i <;> exact Nat.zero_lt_of_lt i.isLt

end Names
end

/-! The candidate tables meet every precondition of the adaptive substitution algorithm. Positivity, the square dimension and the incoming determinant are all consequences of a real selected nonempty support. -/
section
variable {x : Deck} {b : Bool} {i k j u : ℕ}
open Pool Skew Wedge Wedge.Recover
variable {Z : Type} [AddCommGroup Z] [Module F Z]
    {B : Form F Z} {D : Grid F} {μ τ : Mem Z}
variable {K V : Type} {N : ℕ} {f : K → ℕ}
  {c : Channels F IDs V N} {M : Meaning F IDs V K Z}
  {q : (Fin N → F) →ₗ[F] Z} {g : Bool → Child F IDs}
variable [Fintype K] [DecidableEq K] [Nonempty K] [DecidableEq F]

theorem ready (a : Names x f) (p : Physical x D B μ τ)
    (v : Regular (B.table (μ ∘ f))) (m : Model x f μ τ q c M) (r : Responds x f c M g) :
    Proper (x.pool true F) (x.pool false F) (x.table D)
      noneChosen noneChosen (g true) (g false) := by
  let e := a.square p v
  exact (m.given r a e).proper (a.positive p v) (wide F x true) (wide F x false)
    (fun _ h => in_bounds F (x:=x) (b:=true) h)
    (fun _ h => in_bounds F (x:=x) (b:=false) h)
    p.display (Model.shown a e μ τ) v

end

end Deck

end NR53.Recovery
