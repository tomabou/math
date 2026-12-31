import Rank2.Internal.Focus

/-! Reduction of a detected obstruction to a six-site move and a
prime representative tuple. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Polynomial
open Rank2.Prime (Edge clean)
open Bag (Live)

variable {K : Type} [Field K] [DecidableEq K] {m n d h w j H : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {P : ℕ[X]} {q : Pool d m}
    {f p : Fin m → Fin m} {σ τ : Fin n → Fin m} {r : Directory m}
    {u t k l x y v : Fin m} {s : Fin 6 → Fin m} {W : Cells m K}

def takeBoth (d m : ℕ) : Code (Obstruction d m) (Focus d m) :=
  .pair (capture d m) (.seq (edits d m) (modes d m true true))

def takeW (m : ℕ) := 24+(6+(editW m+editW m))

theorem updated_ok (g : Gauge K) (D : Docket d m K) (r : Directory m) (f : Fin m → Fin m)
    (u t : Fin m) :
    Cost g (modes d m true true) (((D,r),f),u,t) (revised f (revised f r u) t)
      (editW m+editW m) 12 := by
  have hx := Peek.fst (A := Booklet d m) (B := PairV m) g ((D,r),f) (u,t)
  have hy := Peek.snd (A := Booklet d m) (B := PairV m) g ((D,r),f) (u,t)
  have hf := hx.right.cost (low_track g f)
  have hs := hx.left.right.cost (low_list g r)
  have hu := hy.left.cost (h := 0) trivial
  have ht := hy.right.cost (h := 0) trivial
  have hv := (hf.pair (hs.pair hu)).seq (edit_ok g f r u)
  exact ((hf.pair (hv.pair ht)).seq (edit_ok g f (revised f r u) t)).weaken (by omega) (by decide)

theorem takeBoth_ok (hi : Setup g h z a C b) (r : Directory m) (f p : Fin m → Fin m)
    (u t k l : Fin m) :
    Cost g (takeBoth d m) (record z a C b r f p u t k l)
      (focus z a C b (places f p u t k l) (selected (Rect.normal a C b) f r k l))
      (takeW m) (max h 12) := by
  have he := edits_ok hi r f p u t k l
  have ht := he.seq (updated_ok g (Docket.data z a C b) r f _ _)
  exact ((capture_ok hi r f p u t k l).pair ht).weaken le_rfl (by omega)

def Focused (g : Gauge K) (D : Inspect (Focus d m) m) (z : Fin d → K)
    (a : Left m K) (C : Mid m K) (b : Right m K) (w H : ℕ) :=
  ∀ {n} (s : Fin 6 → Fin m) (r : Directory m) (σ : Fin n → Fin m),
    Lists r σ → Seed a C b s σ → Checks g D (focus z a C b s r) a C b False w H

def proceed (hd : 6 ≤ d) (q : Pool d m) (D : Inspect (Focus d m) m) :
    Inspect (Obstruction d m) m :=
  chain (recoverMinor hd m) (chain (.seq (edits d m) (three q)) (.seq (takeBoth d m) D))

def proceedW (m w j : ℕ) := 24+sixW m + (1+(6+threeW m w + (1+(takeW m+j))))
def proceedH (P : ℕ[X]) (m h d H : ℕ) :=
  max (max h (sixH h)) (max (max h (shiftH P m h d)) (max (max h 12) H))

variable {D : Inspect (Focus d m) m}

theorem proceed_ok (hi : Setup g h z a C b) (hd : 6 ≤ d) (he : Expose.Reveal)
    (hq : Library q w P) (hD : Focused g D z a C b j H)
    (hr : Lists r σ) (hc : Bag.Cluster (Edge (Rect.normal a C b)) x y v f)
    (hf : Frame (Rect.normal a C b) f σ) (hp : Pivots (Rect.normal a C b) f p)
    (hb : Break (Rect.normal a C b) f p u t k l)
    (hv : Pulse.Rigid (clean (view (Rect.normal a C b) σ))) :
    Checks g (proceed hd q D) (record z a C b r f p u t k l) a C b False
      (proceedW m w j) (proceedH P m h d H) := by
  unfold proceed proceedW proceedH
  refine (recoverMinor_ok hi hd hf hp hb he r).next ?_
  intro hm
  have hu := three_ok hi hr hf hv (prefer_live _ hf.part k) (prefer_live _ hf.part l) hq
  refine (Checks.seq (edits_ok hi r f p u t k l) hu).next ?_
  intro hs
  have hy := seed hi.pairwise hi.active hc hf hp hb hm hs
  exact Checks.seq (takeBoth_ok hi r f p u t k l) (hD _ _ _ (hr.selected _ f k l) hy)

end Rank2.Internal.Sack
