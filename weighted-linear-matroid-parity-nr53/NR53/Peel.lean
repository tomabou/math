import NR53.PushTime

/-! Unopened parts are one-child identity operations at this
stage. This permits a single global formula even when many unrelated
branches reach zero together. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}

section
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable {k : H} {o : H → Prop} {d : H → Plate F n}

def still (R : Hubs D H) (p : Fin n → ℤ) (h : Fin n → Pile F)
    (P : FamilyOut F (Fin n)) : Plate F n :=
  ⟨Wedge.home R,0,0,by intro x; simp,h,p,fun _ => P⟩

omit [Fintype U] in
theorem still_centers (R : Hubs D H) (k : H) :
    centers (Wedge.home R) {i | R.ofAxis i = k} = {R.hub k} := by
  ext i
  change (R.ofAxis i = k ∧ R.hub (R.ofAxis i) = i) ↔ i = R.hub k
  constructor
  · rintro ⟨a,b⟩; rw [a] at b; exact b.symm
  · rintro rfl; simp only [R.own,and_self]

omit [Fintype U] in
theorem still_expose (R : Hubs D H) (p : Fin n → ℤ) (h : Fin n → Pile F)
    (P : FamilyOut F (Fin n)) (j : Fin n) {x : Ext F (Fin n → F)}
    (a : OnAxes L x) :
    (still R p h P).expose j x = x := by
  rw [Plate.expose,no_contact a (A := matrixForm (still R p h P).alt)
    (fun _ _ _ _ => by rw [matrix_at];rfl)]
  exact a.fixed (fun i _ => by rw [Plate.axis_at];simp [still])

omit [Fintype U] in
theorem still_inside (a : Shelf s p h (R.hub k) {i | R.ofAxis i = k} (P k))
    (w : ∀ i, s i % 2 = 1) :
    (still R p h (P k)).Inside s (R.hub k) {i | R.ofAxis i = k} (P k) := by
  let z := still R p h (P k)
  have v : centers z.pin {i | R.ofAxis i = k} = {R.hub k} := still_centers R k
  refine ⟨?_,?_,rfl,fun _ _ e => (e rfl).elim,fun _ _ _ _ _ => rfl,
    fun _ _ _ _ e => (e rfl).elim,?_⟩
  · intro i e
    rw [v]
    exact congrArg R.hub e
  · intro i e
    rw [v,Set.mem_singleton_iff] at e
    subst i
    exact (by_hub R k).symm.le
  · rw [v]
    change Related (Join (fun _ : Fin n => P k) {R.hub k}) (P k) (z.expose (R.hub k))
    rw [only_one (P := fun _ : Fin n => P k) (k := R.hub k) (a.real w).empty]
    have e (x) (b : ℤ) (u : Raw (P k) b x) : z.expose (R.hub k) x = x := by
      obtain ⟨_,_,m⟩ := u
      exact still_expose _ _ _ _ _ (a.place m)
    intro b x
    constructor
    · intro m; exact ⟨x,m,e x b m⟩
    · rintro ⟨y,u,rfl⟩; rwa [e y b u]

structure Panel (R : Hubs D H) (s p : Fin n → ℤ) (h : Fin n → Pile F)
    (P : H → FamilyOut F (Fin n)) (o : H → Prop) (k : H) (z : Plate F n) : Prop where
  inside : z.Inside s (R.hub k) {i | R.ofAxis i = k} (P k)
  price : ∀ i, R.ofAxis i = k → p i = z.price i
  lower : ∀ j ∈ centers z.pin {i | R.ofAxis i = k},
    Shelf s z.price z.old j (z.cell j) (z.parts j)
  popped : o k → Unseals s p h (R.hub k) {i | R.ofAxis i = k} (P k) z
  stays : ¬o k → z = still R p h (P k)

omit [Fintype U] in
theorem panels (w : ∀ i, s i % 2 = 1)
    (m : ∀ k, Rim s p h (R.hub k) {i | R.ofAxis i = k} (P k) (o k)) :
    ∃ d : H → Plate F n, ∀ k, Panel R s p h P o k (d k) := by
  apply Classical.axiomOfChoice
  intro k
  by_cases e : o k
  · obtain ⟨z,v⟩ := (m k).1 e
    exact ⟨z,v.info,v.price,v.lower,fun _ => v,fun a => (a e).elim⟩
  · have a := (m k).2 e
    refine ⟨_,still_inside a w,fun _ _ => rfl,?_,fun l => (e l).elim,fun _ => rfl⟩
    intro j u
    change j ∈ centers (Wedge.home R) {i | R.ofAxis i = k} at u
    rw [still_centers,Set.mem_singleton_iff] at u
    subst j
    rw [by_hub] at a
    exact a

end

/-! All child parts exposed at once. Outside a part that opens,
every axis keeps its own original pivot and stack. -/
section
variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable {k : H} {o : H → Prop} {d : H → Plate F n}

structure Peel (R : Hubs D H) (s p : Fin n → ℤ) (h : Fin n → Pile F)
    (P : H → FamilyOut F (Fin n)) (o : H → Prop) where
  d : H → Plate F n
  valid : ∀ k, Panel R s p h P o k (d k)

namespace Peel
variable (z : Peel R s p h P o)

def pin (i) := (z.d (R.ofAxis i)).pin i
def coeff (i) := (z.d (R.ofAxis i)).scalar i
def pile (_z : Peel R s p h P o) (i : Fin n) := if o (R.ofAxis i) then Pile.pop (h i) else h i
def part (i) := (z.d (R.ofAxis i)).parts i
def K := Matrix.of fun i j => if R.ofAxis i = R.ofAxis j then (z.d (R.ofAxis i)).K i j else 0

abbrev Tops := {i // z.pin i = i}
abbrev Free := {i // z.pin i ≠ i}

theorem parent (i) : R.ofAxis (z.pin i) = R.ofAxis i :=
  ((z.valid _).inside.child i rfl).1

theorem fixed (i) : z.pin (z.pin i) = z.pin i := by
  rw [pin,z.parent]
  exact ((z.valid _).inside.child i rfl).2

def name (i : Fin n) : z.Tops := ⟨z.pin i,z.fixed i⟩

theorem same (i) : z.pin i = i ↔ i ∈ centers (z.d (R.ofAxis i)).pin
    {l | R.ofAxis l = R.ofAxis i} := ⟨fun a => ⟨rfl,a⟩,fun a => a.2⟩

theorem own (i : z.Tops) : z.name i.val = i := Subtype.ext i.property

theorem child (i : z.Tops) :
    {l | z.name l = i} = (z.d (R.ofAxis i.val)).cell i.val := by
  let a := z.valid (R.ofAxis i.val)
  ext l
  change z.name l = i ↔ (z.d _).pin l = _
  rw [Subtype.ext_iff]
  constructor
  · intro u
    have f : R.ofAxis l = R.ofAxis i.val := (z.parent l).symm.trans (congrArg R.ofAxis u)
    rw [← f]
    exact u
  · intro u
    have f : R.ofAxis l = R.ofAxis i.val :=
      a.inside.subset i.val ((z.same _).mp i.property) u
    change z.pin l = i.val
    rw [pin,f]; exact u

theorem past (i) : Pile.Same ((z.d (R.ofAxis i)).old i) (z.pile i) := by
  rw [pile]
  split
  next a => exact ((z.valid _).popped a).points.from_old _ rfl
  next a =>
    rw [(z.valid _).stays a]
    exact Pile.Same.refl _

theorem lower (i : z.Tops) :
    Shelf s p z.pile i.val {l | z.name l = i} (z.part i.val) := by
  have m := ((z.same _).mp i.property)
  have a := z.valid (R.ofAxis i.val)
  rw [z.child]
  refine (a.lower i.val m).move (fun j e => (a.price _ (a.inside.subset _ m e)).symm) ?_
  intro j v
  have w : R.ofAxis j = R.ofAxis i.val := a.inside.subset i.val m v
  simpa only [w] using z.past j

theorem has_other (i : z.Tops) : ∃ j : z.Free, z.name j.val = i := by
  obtain ⟨l,v,u⟩ := (z.lower i).other
  have y : z.pin l = i.val := congrArg Subtype.val (show z.name l = i from v)
  exact ⟨⟨l,by rw [y];exact u.symm⟩,v⟩

end Peel

end

end NR53.Front
