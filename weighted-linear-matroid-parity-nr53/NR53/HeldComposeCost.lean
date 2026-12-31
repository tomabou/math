import NR53.HeldFrame
import NR53.HeldPeelCost

/-! Two-dimensional composition inside a held pair. A straight direction and a direction with the endpoints stored in reverse order are allowed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}

section
variable {z : Frame F} {x : Stop F}
variable {b o : Bool} {D : Board F} {a d : Ray F} {L R : Basis F}

def WithinPair (r t : ℕ) (a : Ray F) :=
  (a.1.1 = r ∨ a.1.1 = t) ∧ (a.1.2 = r ∨ a.1.2 = t)

def component (a : Ray F) (i : ℕ) :=
  (if a.1.1 = i then a.2.1 else 0) + (if a.1.2 = i then a.2.2 else 0)

def combine (r t : ℕ) (a d : Ray F) (x y : F) : Ray F :=
  ((r,t),x*component a r+y*component d r,x*component a t+y*component d t)

theorem WithinPair.rewrite (v : WithinPair r t a) (e : r ≠ t) (d : Ray F) (B : Grid F) :
    probe B a d = component a r*probe B (site r) d + component a t*probe B (site t) d := by
  obtain ⟨h|h,l|l⟩ := v <;>
    simp [probe,site,apply4,mix,component,h,l,e,e.symm] <;> ring

theorem probe_combine (e : r ≠ t) (v : WithinPair r t a) (g : WithinPair r t d)
    (x y : F) (q : Ray F) (B : Grid F) :
    probe B (combine r t a d x y) q = x * probe B a q + y * probe B d q := by
  rw [v.rewrite e,g.rewrite e]
  simp only [probe,apply4,combine,mix,site]
  ring

def Centered (i r : ℕ) (a : Ray F) :=
  a = site i ∨ a = tilt i r a.2.2

def accumulate (i r : ℕ) (a : Ray F) (v : F) := tilt i r (a.2.2 + v)

theorem centered_accumulated {v : F} : Centered i r (accumulate i r a v) :=
  Or.inr rfl

theorem probe_accumulate (e : Centered i r a) (v : F) (B : Grid F) (d : Ray F) :
    probe B (accumulate i r a v) d = probe B a d + v * probe B (site r) d := by
  rcases e with h | h
  · subst a
    simp [accumulate,tilt,probe,site,apply4,mix]
  · conv => rhs;rw [h]
    simp [accumulate,tilt,probe,site,apply4,mix,add_mul,add_assoc]

/-! P.19.2. Accumulate a signed shear or a two-axis transformation in the held directions. These operations neither read nor change any entry of the base matrix. -/
section

abbrev Block (F : Type) := (F × F) × F × F

def shear (z : Frame F) (b : Bool) (i r : ℕ) (v : F) :=
  let L := side z b
  setSide z b z.2.1 (store L i (accumulate i r (L i) v))

def rotate (z : Frame F) (b : Bool) (r t : ℕ) (M : Block F) :=
  let L := side z b
  let a := combine r t (L r) (L t) M.1.1 M.1.2
  let d := combine r t (L r) (L t) M.2.1 M.2.2
  setSide z b z.2.1 (store (store L r a) t d)

def oriented (z : Frame F) (b : Bool) (i j : ℕ) := view z (axis b i j) (axis b j i)

theorem oriented_eq :
    oriented z b i j = probe (line z.2.1 b) (side z b i) (side z (!b) j) := by
  cases b
  · exact (probe_transpose (B:=read z.2.1) _ _).symm
  · rfl

theorem oriented_set :
    oriented (setSide z b D L) b i j = probe (line D b) (L i) (side z (!b) j) := by
  rw [oriented_eq]
  cases b <;> rfl

variable {v : F} {M : Block F}

theorem oriented_shear (e : Centered i r (side z b i)) (a : side z b r = site r) :
    oriented (shear z b i r v) b k j =
      if k = i then oriented z b i j + v * oriented z b r j else oriented z b k j := by
  unfold shear
  rw [oriented_set]
  by_cases h : k = i
  · subst k
    rw [store_same,probe_accumulate e,ite_eq_left rfl,oriented_eq,oriented_eq,a]
  rw [store_other _ _ h,ite_eq_right h,oriented_eq]

theorem oriented_rotate (e : r ≠ t) (a : WithinPair r t (side z b r))
    (d : WithinPair r t (side z b t)) :
    oriented (rotate z b r t M) b k j =
      if k = r then M.1.1*oriented z b r j + M.1.2*oriented z b t j
      else if k = t then M.2.1*oriented z b r j + M.2.2*oriented z b t j
      else oriented z b k j := by
  unfold rotate
  rw [oriented_set]
  by_cases h : k = t
  · subst k
    rw [store_same,probe_combine e a d,ite_eq_right e.symm,ite_eq_left rfl,
      oriented_eq,oriented_eq]
  rw [store_other _ _ h,ite_eq_right h]
  by_cases l : k = r
  · subst k;rw [store_same,probe_combine e a d,ite_eq_left rfl,oriented_eq,oriented_eq]
  rw [store_other _ _ l,ite_eq_right l,oriented_eq]

theorem Fits.write (e : Fits n L) (u : In n a) : Fits n (store L i a) := by
  intro j h
  by_cases l : j = i
  · subst j;rw [store_same];exact u
  rw [store_other _ _ l];exact e j h

theorem Stored.shear (e : Stored z w) (u : i < width z b) (l : r < width z b) :
    Stored (Held.shear z b i r v) w :=
  e.change e.good e.short ((e.fit b).write ⟨u,l⟩)

theorem Stored.rotate (e : Stored z w) (u : r < width z b) (l : t < width z b) :
    Stored (Held.rotate z b r t M) w :=
  e.change e.good e.short (((e.fit b).write ⟨u,l⟩).write ⟨u,l⟩)

end

end

/-! No scan is needed to modify a held coefficient or to compose a pair transformation. Both are fixed-cost programs, including the case when the stored supports have different orders. -/
section
variable {x : I → X} {rows cols : I → ℕ} {A₀ : I → Grid F}
  {T₀ : I → ℝ} {z : X → Board F} {g : X → Grid F}
variable {b o : X → Bool} {i j r t : X → ℕ} {a d : X → Ray F} {cap : I → ℕ}
variable {f : X → Frame F} {L : X → Basis F} {u : X → Mem Bool}
variable {y v : X → F} {M : X → Block F}

theorem fixed_component (q : Fixed F a) (e : Fixed F i) :
    Fixed F (fun k => component (a k) (i k)) :=
  (Fixed.by_test (q.fst.fst.eq e) q.snd.fst (.lit 0)).add
    (Fixed.by_test (q.fst.snd.eq e) q.snd.snd (.lit 0))

theorem fixed_combine (h : Fixed F r) (l : Fixed F t) (q : Fixed F a) (s : Fixed F d)
    (c : Fixed F v) (e : Fixed F y) :
    Fixed F (fun k => combine (r k) (t k) (a k) (d k) (v k) (y k)) :=
  (h.pair l).pair (((c.mul (fixed_component q h)).add (e.mul (fixed_component s h))).pair
    ((c.mul (fixed_component q l)).add (e.mul (fixed_component s l))))

theorem fixed_shear (q : Fixed F f) (s : Fixed F b) (h : Fixed F i)
    (g : Fixed F r) (c : Fixed F v) :
    Fixed F (fun k => shear (f k) (b k) (i k) (r k) (v k)) := by
  have a := fixed_side q s
  exact fixed_setSide q s q.snd.fst
    (a.put h ((h.pair g).pair ((Fixed.lit 1).pair (((a.get h).snd.snd).add c))))

theorem fixed_rotate (q : Fixed F f) (s : Fixed F b) (h : Fixed F r)
    (g : Fixed F t) (c : Fixed F M) :
    Fixed F (fun k => rotate (f k) (b k) (r k) (t k) (M k)) := by
  have a := fixed_side q s
  have l := fixed_combine h g (a.get h) (a.get g) c.fst.fst c.fst.snd
  have p := fixed_combine h g (a.get h) (a.get g) c.snd.fst c.snd.snd
  exact fixed_setSide q s q.snd.fst ((a.put h l).put g p)

end

end NR53.Held
