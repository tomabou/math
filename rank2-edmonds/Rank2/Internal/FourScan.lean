import Rank2.Internal.InvokeBag
import Rank2.Internal.Roster

/-! Testing the three modified representative tuples is paid only
for the one pair located by the quadratic scan. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Cut Polynomial
open Rank2.Prime (Edge clean)
open Bag (Live)

abbrev Booklet (d m : ℕ) := Both (Desk d m) (Track m)
abbrev Edits (d m : ℕ) := Both (Booklet d m) (PairV m)

variable {K : Type} [Field K] [DecidableEq K] {m n d h w : ℕ}
    {a : Left m K} {b : Right m K} {C : Mid m K}
    {g : Gauge K} {z : Fin d → K} {P : ℕ[X]} {q : Pool d m}
    {f : Fin m → Fin m} {σ : Fin n → Fin m} {r : Directory m} {u t : Fin m}

def booklet (z : Fin d → K) (a : Left m K) (C : Mid m K) (b : Right m K)
    (r : Directory m) (f : Fin m → Fin m) : Booklet d m K :=
  (desk z a C b r,f)

omit [DecidableEq K] in
theorem Setup.desk (hi : Setup g h z a C b) (r : Directory m) :
    Low g h (Desk d m) (Sack.desk z a C b r) :=
  ⟨hi.low,(low_list g r).mono (Nat.zero_le h)⟩

omit [DecidableEq K] in
theorem Setup.booklet (hi : Setup g h z a C b) (r : Directory m) (f : Fin m → Fin m) :
    Low g h (Booklet d m) (Sack.booklet z a C b r f) :=
  ⟨hi.desk r,(low_track g f).mono (Nat.zero_le h)⟩

def edited (x : SiteAddr (Edits d m) m) (p : Code (Edits d m) (ListW m)) :=
  Code.seq (.pair (.seq .fst .snd) (.pair p x)) (edit m)

def baseList (d m : ℕ) : Code (Edits d m) (ListW m) :=
  .seq (.seq .fst .fst) .snd

def modes (d m : ℕ) (u t : Bool) : Code (Edits d m) (ListW m) :=
  let s := if u then edited (.seq .snd .fst) (baseList d m) else baseList d m
  if t then edited (.seq .snd .snd) s else s

def modify (f : Fin m → Fin m) (x : Fin m) (s : Bool) (σ : Fin n → Fin m) :=
  if s then replace f σ x else σ

def shift (q : Pool d m) (i j : Bool) : Inspect (Edits d m) m :=
  .seq (.pair (.seq (.seq .fst .fst) .fst) (modes d m i j)) (invoke q)

def shiftW (m w : ℕ) := (editW m+editW m)+invokeW m w
def shiftH (P : ℕ[X]) (m h d : ℕ) := max (max h 12) (subH P m h d)

theorem shift_ok (hi : Setup g h z a C b) (hr : Lists r σ)
    (i j : Bool) (hq : Library q w P)
    (hp : Naji.Prime (Edge (view (Rect.normal a C b) (modify f t j (modify f u i σ))))) :
    Checks g (shift q i j) (booklet z a C b r f,u,t) a C b
      (Quiet (Rect.normal a C b) (modify f t j (modify f u i σ)))
      (shiftW m w) (shiftH P m h d) := by
  have hx := Peek.fst (A := Booklet d m) (B := PairV m) g (booklet z a C b r f) (u,t)
  have hy := Peek.snd (A := Booklet d m) (B := PairV m) g (booklet z a C b r f) (u,t)
  have hf := hx.right.cost (low_track g f)
  have hs := hx.left.right.cost (low_list g r)
  have hu := hy.left.cost (h := 0) trivial
  have ht := hy.right.cost (h := 0) trivial
  let a₁ := if i then revised f r u else r
  let a₂ := if j then revised f a₁ t else a₁
  have h₁ : Lists a₁ (modify f u i σ) := by
    cases i
    · exact hr
    · exact hr.revised _ _
  have h₂ : Lists a₂ (modify f t j (modify f u i σ)) := by
    cases j
    · exact h₁
    · exact h₁.revised _ _
  have hv : Cost g (if i then edited (.seq .snd .fst) (baseList d m) else baseList d m)
      (booklet z a C b r f,u,t) a₁ (editW m) 12 := by
    cases i
    · exact hs.weaken (Nat.zero_le _) (by decide)
    exact ((hf.pair (hs.pair hu)).seq (edit_ok g f r u)).weaken (by omega) (by decide)
  have hw : Cost g (modes d m i j) (booklet z a C b r f,u,t) a₂ (editW m+editW m) 12 := by
    cases j
    · exact hv.weaken (Nat.le_add_right ..) le_rfl
    exact ((hf.pair (hv.pair ht)).seq (edit_ok g f a₁ t)).weaken (by omega) (by decide)
  exact (Checks.seq ((hx.left.left.cost hi.low).pair hw) (invoke_ok hi h₂ hp hq)).weaken
    (by unfold shiftW; omega) le_rfl

def three (q : Pool d m) : Inspect (Edits d m) m :=
  chain (shift q true false) (chain (shift q false true) (shift q true true))
def threeW (m w : ℕ) := shiftW m w + (1+(shiftW m w + (1+shiftW m w)))

theorem three_ok (hi : Setup g h z a C b) (hr : Lists r σ)
    (hf : Frame (Rect.normal a C b) f σ)
    (hv : Pulse.Rigid (clean (view (Rect.normal a C b) σ)))
    (hu : Live (Edge (Rect.normal a C b)) f u) (ht : Live (Edge (Rect.normal a C b)) f t)
    (hq : Library q w P) :
    Checks g (three q) (booklet z a C b r f,u,t) a C b (Four (Rect.normal a C b) f σ u t)
      (threeW m w) (shiftH P m h d) := by
  obtain ⟨r₁,e₁⟩ := graph_of_replacement hf.part hf.graph hf.rep hu
  obtain ⟨_,e₂⟩ := graph_of_replacement hf.part hf.graph hf.rep ht
  obtain ⟨_,e₃⟩ := graph_of_replacement hf.part hf.graph r₁ ht
  let W := Rect.normal a C b
  have eh : Naji.Prime (Edge (view W (replace f σ u))) := by rw [e₁]; exact hf.prime
  have ej : Naji.Prime (Edge (view W (replace f σ t))) := by rw [e₂]; exact hf.prime
  have ek : Naji.Prime (Edge (view W (replace f (replace f σ u) t))) := by
    rw [e₃,e₁]; exact hf.prime
  have x := shift_ok (f := f) (u := u) (t := t) hi hr true false hq eh
  have y := shift_ok (f := f) (u := u) (t := t) hi hr false true hq ej
  have z' := shift_ok (f := f) (u := u) (t := t) hi hr true true hq ek
  exact (x.next (fun ha => y.next (fun hb => z'.imp (fun hc => ⟨hv,ha,hb,hc⟩)))).weaken
    le_rfl (by omega)

end Rank2.Internal.Sack
