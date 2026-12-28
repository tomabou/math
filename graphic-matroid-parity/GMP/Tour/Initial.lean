import GMP.Tour.Run
import GMP.Tour.Ordered
import GMP.Tour.Wiring
import GMP.Tour.Rotate

/-!
# Computing the first tour

The marker is the stationary super-root token. We start at its successor
and visit every token once, so the marker receives the last rank. All
later changes will take place strictly before the marker.
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

def successor (d : Digit) (a : Array ℕ) (t : ℕ) :=
  Cost.bind (d t) fun y => Cost.read a y 0

def single (d : Digit) (a : Array ℕ) (t : ℕ) :=
  Cost.bind (successor d a t) fun y => ret (t,1,y)

def startOrder (d : Digit) (a : Array ℕ) (L marker : ℕ) :=
  Cost.bind (successor d a marker) (scan (single d a) L)

def initial (vertices edges : Digit) (V L marker : ℕ) :=
  Cost.bind (rotate vertices V L) fun a => startOrder edges a L marker

def rankAt (p : Points) (t : ℕ) := (point p false t).2

section Syntax

variable {E F : Type} [Field F] [DecidableEq F] {d home : E → Digit} {a : E → Array ℕ}
    {V L marker : E → ℕ}

theorem readSuccessor (hd : ReadDigit F d) (ha : View F a) :
    ReadDigit F (fun z => successor (d z) (a z)) := by
  unfold ReadDigit successor
  apply letExpr hd
  exact .read .index (.comp (.fst (.fst .arg)) ha) (.snd .arg) (.lit .index 0)

theorem readSingle (hd : ReadDigit F d) (ha : View F a) :
    Reads F (fun z => single (d z) (a z)) := by
  unfold Reads single
  apply letExpr (readSuccessor hd ha)
  certify_cost

theorem checkedStartOrder (hd : ReadDigit F d) (ha : View F a)
    (hl : View F L) (hm : View F marker) :
    Checked F (fun z => keep z (startOrder (d z) (a z) (L z) (marker z))) := by
  unfold startOrder
  apply letKeep
  · exact .input (.pair .arg hm) (readSuccessor hd ha)
  have work := checkedScan (E := E × ℕ) ((readSingle hd ha).focus (.fst .arg))
    (.comp (.fst .arg) hl) (.snd .arg)
  exact .output work (.split .fst .arg)

theorem checkedInitial (hh : ReadDigit F home) (hd : ReadDigit F d)
    (hv : View F V) (hl : View F L) (hm : View F marker) :
    Checked F (fun z => keep z (initial (home z) (d z) (V z) (L z) (marker z))) := by
  have first := checkedRotate hh hv hl
  have second := checkedStartOrder (E := E × Array ℕ) (hd.focus (.fst .arg)) (.snd .arg)
    (.comp (.fst .arg) hl) (.comp (.fst .arg) hm)
  exact .pipe first (.output second (.split .fst .arg))

end Syntax

variable {V L marker c b : ℕ} {home mate : ℕ → ℕ} {a : Array ℕ} {d h : Digit}

theorem startOrder_spec (cycle : Cycle L (load a ∘ mate)) (lt : marker < L)
    (eq : ∀ x < L, (d x).1 = mate x) (price : ∀ x < L, (d x).2 ≤ c) :
    let z := startOrder d a L marker
    z.1.size = L ∧ Ordered L marker (load a ∘ mate) (rankAt z.1) ∧
    z.2 ≤ 7+c+L*(c+12) := by
  let next := load a ∘ mate
  let origin := next marker
  obtain ⟨f,r⟩ := cycle.ranks (cycle.bound _ lt)
  have shift (i : ℕ) (hi : i < L) (ne : next i ≠ origin) :
      f (next i) = f i + 1 := r.advance cycle hi ne
  have data : CircuitData L origin (c+3) id (fun _ => 1) next f (single d a) := by
    refine ⟨cycle,cycle.bound _ lt,r.zero,shift,?_,?_⟩
    · intro i hi
      simp only [single,successor,Cost.bind,eq _ hi,Cost.read,ret]
      rfl
    intro i hi
    simp only [single,successor,Cost.bind,Cost.read,ret]
    have := price _ hi
    omega
  obtain ⟨⟨sz,rows⟩,cost⟩ := data.run
  have first : (successor d a marker).1 = origin := by
    simp only [successor,Cost.bind,eq _ lt,Cost.read]
    rfl
  have init : (successor d a marker).2 ≤ c+2 := by
    simp only [successor,Cost.bind,Cost.read]
    have := price _ lt
    omega
  simp only [startOrder,Cost.bind,first]
  refine ⟨sz,⟨cycle,lt,_,r.replace ?_⟩,?_⟩
  · intro i hi
    rw [rankAt,rows _ hi]
  rw [show c+3+9 = c+12 by omega] at cost
  omega

theorem initial_spec (w : Wiring V L home mate) (size : V ≤ L)
    (vertices : ∀ x < V, home x = x) (fit : ∀ x < L, home x < V)
    (lt : marker < L) (eh : ∀ x < L, (h x).1 = home x) (ch : ∀ x < L, (h x).2 ≤ b)
    (ed : ∀ x < L, (d x).1 = mate x) (cd : ∀ x < L, (d x).2 ≤ c) :
    let z := initial h d V L marker
    z.1.size = L ∧
      (∃ rot, Rotation V L home rot ∧ Ordered L marker (rot ∘ mate) (rankAt z.1)) ∧
      z.2 ≤ 15+c+L*(b+c+29) := by
  obtain ⟨_,r,c₁⟩ := rotate_spec size vertices fit eh ch
  obtain ⟨sz,o,c₂⟩ := startOrder_spec (w.circuit r) lt ed cd
  refine ⟨sz,⟨_,r,o⟩,?_⟩
  simp only [initial,Cost.bind]
  rw [show b+c+29 = b+17+(c+12) by omega,Nat.mul_add L (b+17)]
  omega

end GMP.Tour
