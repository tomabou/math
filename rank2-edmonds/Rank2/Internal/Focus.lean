import Rank2.Internal.Obstruction

/-! Select moving representatives and record the invariant required
by the two-site displacement. The numerical routine will only see
a six-entry site vector and a list of chosen representatives. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Polynomial
open Rank2.Prime (Edge clean H)
open Bag (Live)

abbrev Focus (d m : ℕ) := Both (Probe d m) (ListW m)

variable {K : Type} [Field K] [DecidableEq K] {m n d h w : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {P : ℕ[X]} {q : Pool d m}
    {f p : Fin m → Fin m} {σ τ : Fin n → Fin m} {r : Directory m}
    {u t k l x y v : Fin m} {s : Fin 6 → Fin m} {W : Cells m K}

def focus (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K)
    (s : Fin 6 → Fin m) (r : Directory m) : Focus d m K :=
  (probe z a C b s,r)

def Broken (W : Cells m K) (s : Fin 6 → Fin m) :=
  H W (s 2) (s 3) * H W (s 0) (s 1) ≠ H W (s 2) (s 1) * H W (s 0) (s 3)

structure Seed (a : Left m K) (C : Mid m K) (b : Right m K)
    (s : Fin 6 → Fin m) (τ : Fin n → Fin m) : Prop where
  path : Path (Rect.normal a C b) τ (s 4) (s 5)
  rigid : Pulse.Rigid (clean (view (Rect.normal a C b) τ))
  minor : Expose.Minor a C b (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)
  source : ∃ x y z f, Bag.Cluster (Edge (Rect.normal a C b)) x y z f ∧
    Bag.Rep (Edge (Rect.normal a C b)) f τ ∧ ∀ Z : Cells m K, Radial Z f → ¬Broken Z s

def selected (W : Cells m K) (f : Fin m → Fin m) (r : Directory m) (k l : Fin m) :=
  revised f (revised f r (prefer W f k)) (prefer W f l)

omit [DecidableEq K] in
theorem Lists.selected (hr : Lists r σ) (W : Cells m K) (f : Fin m → Fin m) (k l : Fin m) :
    Lists (Sack.selected W f r k l) (choose W f σ k l) :=
  (hr.revised f _).revised f _

omit [DecidableEq K] in
theorem seed (hl : Local a C b (Support.all m)) (ha : Active a b (Support.all m))
    (hc : Bag.Cluster (Edge (Rect.normal a C b)) x y v f)
    (hf : Frame (Rect.normal a C b) f σ) (hp : Pivots (Rect.normal a C b) f p)
    (hb : Break (Rect.normal a C b) f p u t k l)
    (hm : Expose.Minor a C b (p (f t)) (f t) u t k l)
    (hq : Four (Rect.normal a C b) f σ
      (prefer (Rect.normal a C b) f k) (prefer (Rect.normal a C b) f l)) :
    Seed a C b (places f p u t k l) (choose (Rect.normal a C b) f σ k l) :=
  ⟨hb.path hf (Rank2.Prime.standard (hl.framed ha) hl) hp,hb.rigid hf hq,hm,
    x,y,v,f,hc,hf.chosen k l,fun _ h => hb.impossible hf hp h⟩

def preferred (e : SiteAddr (Obstruction d m) m) : SiteAddr (Obstruction d m) m :=
  let a : Code (Obstruction d m) (Flags m) := .seq .fst .snd
  let s := ((a.seq .snd).seq .fst).seq .fst
  let f := (a.seq .fst).seq .snd
  .cond (.read s e) e (.read f e)

theorem preferred_ok {e : SiteAddr (Obstruction d m) m}
    (he : Cost g e (record z a C b r f p u t k l) v 0 0) :
    Cost g (preferred e) (record z a C b r f p u t k l)
      (prefer (Rect.normal a C b) f v) 3 0 := by
  let W := Rect.normal a C b
  have h := (Peek.fst (A := Readout d m) (B := Quad m) g
    (output z a C b r f p) ((u,t),k,l)).right
  have hs := read_mask (h.right.left.left.cost (low_mask g {x | Live (Edge W) f x})) he
  have hf := (h.left.right.cost (low_track g f)).read he
  unfold preferred prefer
  apply hs.choose (w' := 1) (h' := 0)
  · intro hx
    change Live (Edge W) f v at hx
    rw [ite_eq_left hx]
    exact he.weaken (by decide) le_rfl
  · intro hx
    change ¬Live (Edge W) f v at hx
    rw [ite_eq_right hx]
    exact hf

def edits (d m : ℕ) : Code (Obstruction d m) (Edits d m) :=
  .pair (.seq .fst .fst) (.pair (preferred (.seq (.seq .snd .snd) .fst))
    (preferred (.seq (.seq .snd .snd) .snd)))

theorem edits_ok (hi : Setup g h z a C b) (r : Directory m) (f p : Fin m → Fin m)
    (u t k l : Fin m) :
    Cost g (edits d m) (record z a C b r f p u t k l)
      (booklet z a C b r f,prefer (Rect.normal a C b) f k,prefer (Rect.normal a C b) f l) 6 h := by
  have hx := Peek.fst (A := Readout d m) (B := Quad m) g
    (output z a C b r f p) ((u,t),k,l)
  have hy := Peek.snd (A := Readout d m) (B := Quad m) g
    (output z a C b r f p) ((u,t),k,l)
  have he := preferred_ok (hy.right.left.cost (h := 0) trivial)
  have hl := preferred_ok (hy.right.right.cost (h := 0) trivial)
  exact ((hx.left.cost (hi.booklet _ _)).pair (he.pair hl)).weaken (by decide) (by simp)

end Rank2.Internal.Sack
