import FastLDMI.Arms.DNS.Threshold
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Doubling the split threshold

For every accepted side charge against the smaller child, irrespective
of the size of the side returned by either test. The previous failed
threshold is a lower bound for *both* children.
-/

variable {l xs : List V} {mate : V → V} {adj : V → List V} {T : Seg V}
    {G : Gauge V}
variable {root : V → Bool} {F H : V → Stamp V} {v : V}
variable [DecidableEq K]


def light (s u : Finset V) := min u.card (s \ u).card

def unit (k m : ℕ) := 3*trialRate k*(m+1)

def doubled (B : Matrix V V K) (mate : V → V) (v : V) (l : List V) :
    ℕ → ℕ → Seg V → Seg.Reply V
  | n,a,T =>
    let p := threshold B mate v a l T
    let c := steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.jump,
      .read,.read,.read,.add,.mul,.read,.jump,.read,.write,.write]
    match p.result.2,n with
    | some u,_ => ⟨(p.result.1,u),p.time+c⟩
    | none,0 => ⟨(p.result.1,[]),p.time+c⟩
    | none,b+1 =>
      let r := doubled B mate v l b (2*a) p.result.1
      ⟨r.result,p.time+c+r.time⟩

structure ChosenSide (h : V → V) (B : Matrix V V K) (xs : List V) (k : ℕ)
    (s : Finset V) (a : ℕ) (T : Seg V) (p : Seg.Reply V) : Prop where
  index : Index B xs k s p.result.1
  nodup : p.result.2.Nodup
  side : Side h B s p.result.2.toFinset
  time : p.time+reserve xs k p.result.1+unit k s.card*a ≤
    reserve xs k T+4*unit k s.card*light s p.result.2.toFinset

theorem scaled (k m a : ℕ) (e : 0 < a) :
    trialRate k*(a+1)*(m+1)+20 ≤ unit k m*a := by
  have y : 20+trialRate k*(m+1) ≤ 2*trialRate k*(m+1)*a := by
    have z := Nat.mul_le_mul_left (2*trialRate k*(m+1)) (show 1 ≤ a from e)
    have g : 20 ≤ trialRate k*(m+1) := by unfold trialRate;ring_nf;omega
    nlinarith
  unfold unit
  nlinarith

theorem doubled_ok (u : Partners h s mate) (w : Whole h s) (b : Alt B) (p : v ∈ s)
    (g : Index B xs k s T) (e : l.toFinset = s) (d : l.Nodup)
    (q : ∃ t, Side h B s t) (a₀ : 0 < a) (z : s.card ≤ a*2^n)
    (before : ∀ t, Side h B s t → a ≤ 2*t.card) :
    ChosenSide h B xs k s a T (doubled B mate v l n a T) := by
  induction n generalizing T a with
  | _ =>
    rw [doubled.eq_def]
    dsimp only
    have y := threshold_ok u w b p g e d a
    have j := y.detects
    have t := y.time
    have c := scaled k s.card a a₀
    cases m : (threshold B mate v a l T).result.2 with
    | some r =>
      rw [m] at j
      obtain ⟨r₀,h⟩ := j
      refine ⟨y.index,r₀,h,?_⟩
      have l₀ := before _ h
      have l₁ := before _ (cut_other b w h)
      have l₂ : a ≤ 2*light s r.toFinset := by unfold light;omega
      have l₃ := Nat.mul_le_mul_left (unit k s.card) l₂
      rw [show unit k s.card*(2*light s r.toFinset) =
        2*(unit k s.card*light s r.toFinset) by ring] at l₃
      simp only [steps,List.length_cons,List.length_nil]
      rw [mul_assoc 4]
      omega
    | none =>
      rw [m] at j
      change ∀ t, Side h B s t → a < t.card at j
      first
      | have v : s.card ≤ a := by simpa using z
        obtain ⟨t,r⟩ := q
        exact (not_lt.mpr ((card_le_card r.proper.1).trans v) (j t r)).elim
      | rename_i n ih
        have y₁ : s.card ≤ 2*a*2^n := by rw [pow_succ] at z; exact z.trans (by apply le_of_eq;ring)
        have r := ih y.index (a := 2*a) (by omega) y₁ (fun t p => by have := j t p;omega)
        refine ⟨r.index,r.nodup,r.side,?_⟩
        have k' := r.time
        rw [show unit k s.card*(2*a) = 2*(unit k s.card*a) by ring] at k'
        simp only [steps,List.length_cons,List.length_nil]
        omega

end FastLDMI.Arms.DNS
