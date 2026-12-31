import NR53.ConcatCost
import NR53.GuardPaid

/-! Canonical list representation with the top at the last used address. Popping clears the vacated cell. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}

abbrev Data (X : Type) := ℕ × Mem X

def image (x : X) (e : V → X) (v : List V) : Data X :=
  (v.length, fun i => (v.reverse[i]?.map e).getD x)

def push (a : X) (b : Data X) : Data X :=
  (b.1+1,store b.2 b.1 a)
def pop (x : X) (b : Data X) : Data X :=
  (b.1-1,store b.2 (b.1-1) x)
def head (b : Data X) := b.2 (b.1-1)
def read (b : Data X) (i : ℕ) := b.2 (b.1-1-i)
def nil (x : X) : Data X := (0,fun _ => x)

@[simp] theorem image_nil : image x e [] = nil x := by simp [image,nil]
@[simp] theorem length : (image x e u).1 = u.length := rfl

theorem image_cons :
    image x e (p::u) = push (e p) (image x e u) := by
  refine Prod.ext rfl ?_
  funext i
  change _ = store _ u.length (e p) i
  rcases lt_trichotomy i u.length with h|h|h
  · rw [store_other _ _ h.ne]
    simp only [image,List.reverse_cons,
      List.getElem?_append_left (show i < u.reverse.length by simpa)]
  · subst i;simp [image]
  · rw [store_other _ _ h.ne']
    simp [image,List.getElem?_eq_none (show u.reverse.length ≤ i by simpa using h.le),
      List.getElem?_eq_none (show (u.reverse ++ [p]).length ≤ i by simpa)]

@[simp] theorem head_cons : head (image x e (p::u)) = e p := by
  simp [head,image_cons,push]

@[simp] theorem pop_cons : pop x (image x e (p::u)) = image x e u := by
  rw [image_cons]
  apply Prod.ext (by simp [pop,push])
  funext i
  simp only [pop,push,Nat.add_sub_cancel,length]
  by_cases a : i = u.length
  · subst i;simp [image]
  · rw [store_other _ _ a,store_other _ _ a]

theorem reverse_at {i : ℕ} (h : i < u.reverse.length) :
    (image x e u).2 i = e u.reverse[i] := by
  simp only [image,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some]

theorem read_at {i : ℕ} (h : i < u.length) :
    read (image x e u) i = e u[i] := by
  have g : u.length-1-i < u.reverse.length := by rw [List.length_reverse];omega
  rw [read,length,reverse_at g,List.getElem_reverse]
  congr 2
  omega

theorem remap {f : Y → V} {l : List Y} :
    image x e (l.map f) = image x (e ∘ f) l := by
  simp [image,← List.map_reverse,Function.comp_def]

/-! Scalar actions and a linear-time append for list handles. -/
section
variable {a : Y → X} {b : Y → Data X} {i : Y → ℕ}

theorem fixed_nil (h : Fixed F a) : Fixed F (fun y => nil (a y)) :=
  (Fixed.num 0).pair h.empty

theorem fixed_push (h : Fixed F a) (g : Fixed F b) :
    Fixed F (fun y => push (a y) (b y)) :=
  (g.fst.inc (.num 1)).pair (g.snd.put g.fst h)

theorem fixed_head (h : Fixed F b) : Fixed F (fun y => head (b y)) :=
  h.snd.get (h.fst.dec (.num 1))

theorem fixed_pop (h : Fixed F a) (g : Fixed F b) : Fixed F (fun y => pop (a y) (b y)) :=
  (g.fst.dec (.num 1)).pair (g.snd.put (g.fst.dec (.num 1)) h)

theorem fixed_read (h : Fixed F b) (g : Fixed F i) :
    Fixed F (fun y => read (b y) (i y)) :=
  h.snd.get ((h.fst.dec (.num 1)).dec g)

def concat (b c : Data X) :=
  scan c (fun i d => push (b.2 i) d) b.1

def suffix (l : List V) (j : ℕ) := (l.reverse.take j).reverse

@[simp] theorem suffix_zero (l : List V) : suffix l 0 = [] := by simp [suffix]
@[simp] theorem suffix_full (l : List V) : suffix l l.length = l := by
  rw [suffix,List.take_of_length_le (show l.reverse.length ≤ l.length by simp),List.reverse_reverse]

theorem suffix_step (l : List V) {j} (h : j < l.reverse.length) :
    suffix l (j+1) = l.reverse[j] :: suffix l j := by
  simp [suffix,List.take_succ_eq_append_getElem h]

theorem concat_eq :
    concat (image x e u) (image x e v) = image x e (u ++ v) := by
  have g (j : ℕ) (b : j ≤ u.length) :
      scan (image x e v) (fun i d => push ((image x e u).2 i) d) j =
        image x e (suffix u j ++ v) := by
    induction j with
    | zero => simp [scan]
    | succ j ih =>
      have w : j < u.reverse.length := by simpa using (show j < u.length from b)
      rw [scan,ih (Nat.le_of_succ_le b),suffix_step u w,List.cons_append,
        image_cons,reverse_at w]
  simpa only [suffix_full,concat,length] using g u.length le_rfl

theorem paid_concat (b c : I → Data X) (ht : Budget T) (l : ∀ i, ((b i).1:ℝ) ≤ T i) :
    Paid F (fun i => (b i,c i)) (fun i => concat (b i) (c i)) T := by
  let t := Fixed.var (F := F) (X := Data X × Data X)
  let z := Fixed.var (F := F) (X := ((Data X × Data X) × ℕ) × Data X)
  exact t.fst.fst.payScan t.snd (fixed_push (z.fst.fst.fst.snd.get z.fst.snd) z.snd)
    _ ht l

end

end NR53.Reel
