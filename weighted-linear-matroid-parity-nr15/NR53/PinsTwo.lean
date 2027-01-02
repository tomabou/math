import NR53.Pins
import NR53.GateActual
import NR53.PinsContact

/-! Positions N and N+1 are respectively the input and test terminals. Physical contacts include the original signs of both bordered forms. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery.Pins
open Matrix Finset Skew Wedge Wedge.Recover Substitute.Pool
variable {F : Type} [Field F] {N : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {c : Channels F IDs V N} {a : V → Fin N} {A : Form F (Fin N → F)}
  {i j : V} {g : ℕ}

section
variable {d z : Fin N → F}

def idAt : Bool ⊕ Fin N → ℕ
  | .inl false => N
  | .inl true => N+1
  | .inr i => i.val

def label (N k : ℕ) : Bool ⊕ Fin N :=
  if h : k < N then .inr ⟨k,h⟩ else .inl (decide (k ≠ N))

@[simp] theorem numbered (i : Bool ⊕ Fin N) : label N (idAt i) = i := by
  rcases i with (_|_)|i <;> simp [idAt,label]

theorem back (h : g < N+2) : idAt (label N g) = g := by
  unfold label
  split
  · rfl
  rename_i e
  by_cases t : g=N
  · simp [t,idAt]
  simp [idAt,t];omega

def lifted (c : Channels F IDs V N) : Bool ⊕ Fin N → Space F (Fin N) V
  | .inl true => (1,0,0)
  | .inl false => (0,1,0)
  | .inr j => addGates (column c j)

def axes (c : Channels F IDs V N) (k : ℕ) := lifted c (label N k)

theorem liftAt (c : Channels F IDs V N) (i : Fin N) :
    axes c i.val = addGates (column c i) := by
  change lifted c (label N (idAt (.inr i))) = _
  rw [numbered]
  rfl

theorem inside (A : Form F (Fin N → F)) (d z : Fin N → F) (v w : Body F (Fin N) V) :
    (combined A d z).val (addGates v) (addGates w) = (cross A).val v w := by
  change 0 * input z w - 0 * input z v + (0 * input d w - 0 * input d v + _) = _
  simp; rfl

theorem evaluate (A : Form F (Fin N → F)) (d z : Fin N → F) (x y : Space F (Fin N) V) :
    (combined A d z).val x y =
      x.1 * (z ⬝ᵥ y.2.2.1) - y.1 * (z ⬝ᵥ x.2.2.1) +
      (x.2.1 * (d ⬝ᵥ y.2.2.1) - y.2.1 * (d ⬝ᵥ x.2.2.1) +
        (cross A).val x.2.2 y.2.2) := rfl

theorem entries (A : Form F (Fin N → F)) (c : Channels F IDs V N)
    (d z : Fin N → F) (i j : Bool ⊕ Fin N) :
    (combined A d z).val (lifted c i) (lifted c j) =
      Force.build (A.table (axis F)) d z i j := by
  rcases i with (_|_)|i <;> rcases j with (_|_)|j
  all_goals
    simp [evaluate,lifted,show ∀ t : Body F (Fin N) V, addGates t = (0,0,t) from fun _ => rfl,
      show ∀ k, (column c k).1 = axis F k from fun _ => rfl,
      contact,Force.build,Force.addr,border,Skew.cons,Form.table]

end

/-! Embed the two terminal positions and private lines directly into the stored pair table. Coordinates on a physical axis use only the original alternating form. -/
section
variable {x : Deck} {r : V → Fin N}
variable {D : Grid F} {d z : Fin N → F}

section

def ports (c : Channels F IDs V N) (r : V → Fin N) (j : V × Bool) : Fin N :=
  if j.2 then r j.1 else c.pin j.1

def addr (c : Channels F IDs V N) (r : V → Fin N) : Gates V → ℕ :=
  idAt ∘ Force.push (ports c r)

def line (F : Type) [Field F] (N : ℕ) (i : V) : Space F (Fin N) V :=
  addGates (token F (Fin N) i)

theorem axes_eq (c : Channels F IDs V N) (a : Bool ⊕ Fin N) : axes c (idAt a) = lifted c a := by
  rw [axes,numbered]

theorem touch (A : Form F (Fin N → F)) (d z : Fin N → F) (p : Function.Injective c.pin)
    (i : V) (k : ℕ) (h : k < N+2) :
    (combined A d z).val (line F N i) (axes c k) =
      if (c.pin i).val = k then -1 else 0 := by
  obtain ⟨a,rfl⟩ : ∃ a : Bool ⊕ Fin N, idAt a = k := ⟨label _ k,back h⟩
  rw [axes_eq]
  rcases a with (_|_)|j
  · simp [evaluate,lifted,line,token,addGates,idAt,(c.pin i).isLt.ne]
  · have e : (c.pin i).val ≠ N+1 := by omega
    simp [evaluate,lifted,line,token,addGates,idAt,e]
  exact (inside A d z _ _).trans (scalar A p i j)

theorem Sites.physical_in (s : Sites x c r) (m : x.1 = N+2)
    (b : Base x D (combined A d z) (axes c)) :
    Deck.Physical x D (combined A d z) (axes c) (pay x r (line F N)) := by
  apply s.physical b (fun i j h => touch _ _ _ s.pin i j (h.trans_eq m))
  exact fun i j => (inside A d z _ _).trans (pair_zero _ _ _)

omit [Fintype V] [DecidableEq V] in
theorem Sites.addresses (s : Sites x c r) :
    Deck.Addresses x c (addr c r) := ⟨rfl,rfl,fun _ => rfl,fun i => (r i).isLt,s.fixed,s.active⟩

theorem Sites.interpret (s : Sites x c r) (u : x.flex N = false) (v : x.flex (N+1) = false) :
    Deck.Model x (addr c r) (axes c) (pay x r (line F N))
      (addGates.comp inject) c c.internal := by
  refine ⟨?_,s.classes,?_,?_,fun _ _ => id,?_⟩
  · change ∀ k : Gates V, x.flex (addr c r k) = true ↔ ∃ i, some (some (i,true)) = k
    rintro (_|_|⟨i,_|_⟩) <;> simp [addr,Force.push,idAt,ports,u,v,s.active,s.fixed]
  · intro i e _
    rw [liftAt,s.direction i e]; rfl
  · rintro (_|_|⟨i,_|_⟩) h w
    · exact (axes_eq c (.inl true)).symm
    · exact (axes_eq c (.inl false)).symm
    · change arm _ _ (some (some (i,false))) = axes c (c.pin i).val
      rw [Recover.pin,liftAt,s.anchor]
      rfl
    exact False.elim (h (s.active i))
  intro i w h
  exact Channels.inside (c:=c) (u:=w) (i:=i) h (pay x r (line F N))
    (j:=(r i).val) (s.free _ i)

end

/-! A selected physical support is carried into the substitution algorithm by an injective address map. Reversing the two positions of each pair does not change the selected principal submatrix up to simultaneous permutation. -/
section
open Force

theorem identity (c : Channels F IDs V N) (r : V → Fin N) (A : Form F (Fin N → F))
    (d z : Fin N → F) :
    (combined A d z).table (axes c ∘ addr c r) =
      (build (A.table (axis F)) d z).submatrix (Force.push (ports c r)) (Force.push (ports c r)) := by
  ext i j
  simp only [Form.table,of_apply,Function.comp_apply,addr,axes_eq,Matrix.submatrix_apply]
  exact entries _ _ _ _ _ _

theorem selected (s : Function.Injective (ports c r))
    (b : NonsingularOn (build (A.table (axis F)) d z) (actual (Set.range (ports c r)))) :
    Regular ((combined A d z).table (axes c ∘ addr c r)) := by
  rw [identity,range_regular,range_push,inj_push]
  exact ⟨s,b⟩

omit [Fintype V] [DecidableEq V] in
theorem names (s : Function.Injective (ports c r)) (h : x.1 = N+2)
    (u : ∀ i : Bool ⊕ Fin N, x.used (idAt i) = true ↔ i ∈ actual (Set.range (ports c r))) :
    Deck.Names x (addr c r) := by
  have t := (inj_push _).mpr s
  have w : Function.Injective (@idAt N) := fun i j e => by
    rw [← numbered i,← numbered j,e]
  refine ⟨w.comp t,?_,?_,?_⟩
  · intro k
    rw [addr,Function.comp_apply,h]
    rcases Force.push (ports c r) k with (_|_)|i <;> simp [idAt]
    omega
  · intro k
    apply (u _).mpr
    rw [← range_push]
    exact ⟨k,rfl⟩
  intro k a y
  have q := back (a.trans_eq h)
  have t' : label N k ∈ actual (Set.range (ports c r)) := (u _).mp (by rw [q];exact y)
  rw [← range_push] at t'
  obtain ⟨i,e⟩ := t'
  exact ⟨i,(congrArg idAt e).trans q⟩

end

/-! From a physical two-terminal witness to the executable cofactor input with the full list of price-compatible directions. -/
section
variable {K : Matrix (Fin N) (Fin N) F}
  {g : Bool → Child F IDs}

structure Two (x : Deck) (c : Channels F IDs V N) (r : V → Fin N)
    (D : Grid F) (K : Matrix (Fin N) (Fin N) F) (d z : Fin N → F) : Prop extends Sites x c r where
  dim : x.1 = N+2
  source : x.flex N = false
  test : x.flex (N+1) = false
  used : ∀ i : Bool ⊕ Fin N, x.used (idAt i) = true ↔ i ∈ Force.actual (Set.range (ports c r))
  inj : Function.Injective (ports c r)
  valid : NonsingularOn (Force.build K d z) (Force.actual (Set.range (ports c r)))
  alt : Alt K
  zero : ∀ i j, x.present (idAt i) → x.present (idAt j) →
    x.row (idAt i) = x.row (idAt j) → Force.build K d z i j = 0
  grid : ∀ i j, x.present (idAt i) → x.present (idAt j) →
    x.row (idAt i) = true → x.row (idAt j) = false →
      D (x.num (idAt i)) (x.num (idAt j)) = Force.build K d z i j

namespace Two
variable (h : Two x c r D K d z)
include h

omit [Fintype V] [DecidableEq V] in
theorem named : Deck.Names x (addr c r) := names h.inj h.dim h.used

omit [Fintype V] [DecidableEq V] in
theorem matrix : (matrixForm h.alt).table (axis F) = K := by
  ext i j; exact matrix_at h.alt i j

theorem base : Base x D (combined (matrixForm h.alt) d z) (axes c) := by
  constructor
  · intro i m j n u v s
    rw [axes,axes,entries,h.matrix]
    have y := h.zero (label N i) (label N j)
    rw [back (m.trans_eq h.dim),back (n.trans_eq h.dim)] at y
    exact y u v s
  intro i m j n u v a b
  rw [axes,axes,entries,h.matrix]
  have y := h.grid (label N i) (label N j)
  rw [back (m.trans_eq h.dim),back (n.trans_eq h.dim)] at y
  exact y u v a b

theorem physical : Deck.Physical x D (combined (matrixForm h.alt) d z)
    (axes c) (pay x r (line F N)) :=
  h.physical_in h.dim h.base

theorem regular : Regular ((combined (matrixForm h.alt) d z).table (axes c ∘ addr c r)) :=
  selected h.inj (by rw [h.matrix]; exact h.valid)

theorem model : Deck.Model x (addr c r) (axes c) (pay x r (line F N))
    (addGates.comp inject) c c.internal := h.interpret h.source h.test

theorem ready [DecidableEq F] (t : Deck.Responds x (addr c r) c c.internal g) :
    Proper (x.pool true F) (x.pool false F) (x.table D)
      noneChosen noneChosen (g true) (g false) :=
  Deck.ready h.named h.physical h.regular h.model t

end Two

end

end

end NR53.Recovery.Pins
