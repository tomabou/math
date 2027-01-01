import Transfer
import Interaction

/-! # One common regular choice of eliminated variables

Over an infinite field, a finite family of attainable open conditions
on a coordinate space has a simultaneous solution. We apply this to
all scalar restrictions and interaction tests in one proof.
-/

open Filter RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank
variable {I F : Type*} [Field F]

def On (S : I → Prop) (x : I → F) : Prop := ∀ i, ¬ S i → x i = 0

namespace On
variable {S T : I → Prop} {x y : I → F}

theorem mono (h : On S x) (sub : ∀ ⦃i⦄, S i → T i) : On T x :=
  fun i ni => h i (fun si => ni (sub si))

theorem zero (S : I → Prop) : On S (0 : I → F) := fun _ _ => rfl

theorem add (hx : On S x) (hy : On S y) : On S (x+y) := by
  intro i hi
  simp [hx i hi, hy i hi]

theorem sub (hx : On S x) (hy : On S y) : On S (x-y) := by
  intro i hi
  simp [hx i hi, hy i hi]

theorem smul (hx : On S x) (s : F) : On S (s • x) := by
  intro i hi
  simp [hx i hi]

theorem empty (h : On (support []) x) : x = 0 := by
  funext i
  exact h i (by simp [support])

theorem split (h : On (fun i => S i ∨ T i) x) :
    ∃ y z, On S y ∧ On T z ∧ x = y + z := by
  classical
  let y := fun i => if S i then x i else 0
  refine ⟨y, x-y, fun i hi => if_neg hi, ?_, ?_⟩
  · intro i hi
    by_cases si : S i
    · simp [y, si]
    · simp [y, si, h i (by tauto)]
  · abel

end On

def OpenLine (P : (I → F) → Prop) := ∀ (z w : I → F) (c : F), P (z + c • w) →
    ∀ᶠ t : F in cofinite, P (z + t • w)

def Reach (S : I → Prop) (P : (I → F) → Prop) := ∃ x, On S x ∧ P x
def Further (T : I → Prop) (P : (I → F) → Prop) (z : I → F) :=
  ∃ x, On T x ∧ P (z+x)

variable {S T : I → Prop} {P Q : (I → F) → Prop}

theorem OpenLine.and (p : OpenLine P) (q : OpenLine Q) :
    OpenLine (fun x => P x ∧ Q x) :=
  fun z w c h => (p z w c h.1).and (q z w c h.2)

theorem OpenLine.further (p : OpenLine P) (T : I → Prop) :
    OpenLine (Further T P) := by
  rintro z w c ⟨x, hx, h⟩
  rw [add_right_comm] at h
  filter_upwards [p _ _ _ h] with t ht
  exact ⟨x, hx, by rwa [add_right_comm]⟩

theorem reach_union :
    Reach (fun i => S i ∨ T i) P ↔ Reach S (Further T P) := by
  constructor
  · rintro ⟨x, hx, hp⟩
    obtain ⟨y,z,hy,hz,rfl⟩ := hx.split
    exact ⟨y,hy,z,hz,hp⟩
  · rintro ⟨y,hy,z,hz,hp⟩
    exact ⟨_, (hy.mono (fun _ => Or.inl)).add (hz.mono (fun _ => Or.inr)),hp⟩

theorem Reach.mono (h : Reach S P) (sub : ∀ ⦃i⦄, S i → T i) : Reach T P := by
  obtain ⟨x,hx,px⟩ := h
  exact ⟨x,hx.mono sub,px⟩

theorem reach_and [Infinite F] (op : OpenLine P) (oq : OpenLine Q)
    (p : Reach S P) (q : Reach S Q) : Reach S (fun z => P z ∧ Q z) := by
  obtain ⟨x,hx,px⟩ := p
  obtain ⟨y,hy,qy⟩ := q
  have hp := op x (y-x) 0 (by simpa using px)
  have hq := oq x (y-x) 1 (by simpa using qy)
  obtain ⟨t,ht⟩ := (hp.and hq).exists
  exact ⟨_,hx.add ((hy.sub hx).smul t),ht⟩

theorem simultaneous [Infinite F] {J : Type*} [Finite J]
    (q : J → (I → F) → Prop) (oq : ∀ j, OpenLine (q j)) (op : OpenLine P)
    (p : Reach S P) :
    ∃ x, On S x ∧ P x ∧ ∀ j, Reach S (q j) → q j x := by
  classical
  letI := Fintype.ofFinite J
  let cond := fun s : Finset J => fun x => P x ∧ ∀ j ∈ s, Reach S (q j) → q j x
  have oc (s : Finset J) : OpenLine (cond s) := by
    intro z w c h
    refine (op z w c h.1).and (eventually_all.mpr ?_)
    intro j
    by_cases hj : j ∈ s ∧ Reach S (q j)
    · exact (oq j z w c (h.2 _ hj.1 hj.2)).mono fun _ hx _ _ => hx
    · exact Eventually.of_forall fun _ hj' hr => (hj ⟨hj',hr⟩).elim
  suffices aux : ∀ s, Reach S (cond s) by
    obtain ⟨x,hx,px,h⟩ := aux Finset.univ
    exact ⟨x,hx,px,fun j => h j (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [cond] using p
  | @insert a s _ ih =>
    by_cases ha : Reach S (q a)
    · obtain ⟨x,hx,⟨px,hs⟩,qa⟩ := reach_and (oc s) (oq a) ih ha
      refine ⟨x,hx,px,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact fun _ => qa
      · exact hs j mem
    · obtain ⟨x,hx,px,hs⟩ := ih
      refine ⟨x,hx,px,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact fun h => (ha h).elim
      · exact hs j mem

namespace Net
variable (p : Net I F)

def ScalarTest (x : I → F) := p.OK x ∧ p.h x ≠ 0
def N (S : I → Prop) := Reach S p.ScalarTest

theorem N_mono (h : p.N S) (sub : ∀ ⦃i⦄, S i → T i) : p.N T :=
  Reach.mono h sub

theorem vanishes (h : ¬ p.N S) {z : I → F} (on : On S z) (ok : p.OK z) :
    p.h z = 0 := by
  by_contra hn
  exact h ⟨z,on,ok,hn⟩

variable [DecidableEq I]

def EdgeTest (i j : I) (x : I → F) := p.OK x ∧ (p.move x).H i j ≠ 0
def E (S : I → Prop) (i j : I) := Reach S (p.EdgeTest i j)
def Good (x : I → F) := p.OK x ∧ (p.move x).Active

theorem E_mono {i j : I} (h : p.E S i j) (sub : ∀ ⦃i⦄, S i → T i) : p.E T i j :=
  Reach.mono h sub

@[simp] theorem E_nil (i j : I) : p.E (support []) i j ↔ p.H i j ≠ 0 := by
  constructor
  · rintro ⟨x,hx,_,hn⟩
    simpa [hx.empty] using hn
  · exact fun hn => ⟨0, On.zero _, p.OK_zero, by simpa using hn⟩

theorem E_initial {i j : I} (h : p.H i j ≠ 0) (S : I → Prop) : p.E S i j :=
  ⟨0, On.zero _, p.OK_zero, by simpa using h⟩

variable [Fintype I]

omit [DecidableEq I] in
theorem open_ok : OpenLine p.OK := fun _ _ _ h => (OK_line h).1

omit [DecidableEq I] in
theorem open_scalar : OpenLine p.ScalarTest :=
  fun _ _ _ h => (OK_line h.1).1.and ((h_line h.1).nz h.2)

theorem open_edge (i j : I) : OpenLine (p.EdgeTest i j) :=
  fun _ _ _ h => (OK_line h.1).1.and ((H_line h.1 i j).nz h.2)

theorem open_good : OpenLine p.Good := by
  intro z w c h
  exact (OK_line h.1).1.and
    ((eventually_all.mpr (fun i => (b_line h.1 i).nz (h.2.1 i))).and
     (eventually_all.mpr (fun i => (row_line h.1 i).nz (h.2.2 i))))

variable [Infinite F]

omit [Fintype I] [Infinite F] in
theorem reach_good (ha : p.Active) (S : I → Prop) : Reach S p.Good :=
  ⟨0, On.zero S, p.OK_zero, by simpa using ha⟩

/-- Eliminate S by a single specialization, preserving all possible
future tests. The scalar part assumes that h restricted to S vanishes. -/
theorem generic_move (ha : p.Active) (S : I → Prop) :
    ∃ z, On S z ∧ p.Good z ∧
      (∀ T, ¬ p.N S → ((p.move z).N T ↔ p.N (fun i => T i ∨ S i))) ∧
      ∀ T i j, (p.move z).E T i j ↔ p.E (fun k => T k ∨ S k) i j := by
  let J := (I → Prop) × Option (I × I)
  let funs : J → (I → F) → Prop := fun u => Further u.1
    (match u.2 with | none => p.ScalarTest | some (i,j) => p.EdgeTest i j)
  have opened : ∀ j, OpenLine (funs j) := by
    rintro ⟨T, _ | ⟨i,j⟩⟩
    · exact p.open_scalar.further T
    · exact (p.open_edge i j).further T
  obtain ⟨z,sz,gz,all⟩ :=
    simultaneous funs opened p.open_good (p.reach_good ha S)
  have ok := gz.1
  refine ⟨z,sz,gz,?_,?_⟩
  · intro T zero
    have h0 := p.vanishes zero sz ok
    constructor
    · rintro ⟨x,tx,ox,hn⟩
      refine ⟨z+x, (sz.mono (fun _ => Or.inr)).add (tx.mono (fun _ => Or.inl)),
        (OK_move ok x).mp ox,?_⟩
      rwa [h_move ok ox, h0, zero_add]
    · intro h
      have h' : p.N (fun i => S i ∨ T i) := p.N_mono h fun _ => Or.symm
      obtain ⟨x,tx,ox,hn⟩ := all (T,none) (reach_union.mp h')
      have ox' := (OK_move ok x).mpr ox
      refine ⟨x,tx,ox',?_⟩
      rwa [h_move ok ox',h0,zero_add] at hn
  · intro T i j
    constructor
    · rintro ⟨x,tx,ox,hn⟩
      refine ⟨z+x, (sz.mono (fun _ => Or.inr)).add (tx.mono (fun _ => Or.inl)),
        (OK_move ok x).mp ox,?_⟩
      rwa [move_move ok ox]
    · intro h
      have h' : p.E (fun k => S k ∨ T k) i j := p.E_mono h fun _ => Or.symm
      obtain ⟨x,tx,ox,hn⟩ := all (T,some (i,j)) (reach_union.mp h')
      have ox' := (OK_move ok x).mpr ox
      refine ⟨x,tx,ox',?_⟩
      rwa [move_move ok ox'] at hn

end Net
end SymbolicRank

