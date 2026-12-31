import NR53.Fixed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Loop rules derived from exact execution. An invariant can value
each iteration using the actual state before that iteration. -/
set_option autoImplicit false
namespace NR53
open Finset

variable {F X Y Z S : Type} [Field F] [DecidableEq F]

theorem iterations_spec (body : (X × ℕ) × S → S × ℕ) (x : X)
    (state : ℕ → S) (t : ℕ → ℕ) (n : ℕ)
    (step : ∀ i < n, (body ((x,i),state i)).1 = state (i+1) ∧
      (body ((x,i),state i)).2 ≤ t i) :
    (iterations body x (state 0) n).1 = state n ∧
    (iterations body x (state 0) n).2 ≤ 1 + ∑ i ∈ range n, (t i + 2) := by
  induction n with
  | zero => simp [iterations]
  | succ n ih =>
    obtain ⟨hx,hb⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨he,ht⟩ := step n (by omega)
    simp only [iterations,hx,sum_range_succ]
    exact ⟨he,by omega⟩

theorem iterations_bound (body : (X × ℕ) × S → S × ℕ) (x : X)
    (state : ℕ → S) (t n : ℕ)
    (step : ∀ i < n, (body ((x,i),state i)).1 = state (i+1) ∧
      (body ((x,i),state i)).2 ≤ t) :
    (iterations body x (state 0) n).1 = state n ∧
    (iterations body x (state 0) n).2 ≤ 1 + n*(t+2) := by
  simpa using iterations_spec body x state (fun _ => t) n step

def scan (s : S) (body : ℕ → S → S) : ℕ → S
  | 0 => s
  | n+1 => body n (scan s body n)

theorem Computes.iterate {n a b t : X → ℕ} {s : X → S}
    {body : (X × ℕ) × S → S} {u : (X × ℕ) × S → ℕ}
    (count : Computes F n a) (init : Computes F s b) (step : Computes F body u)
    (limit : ∀ (x : X) i, i < n x → ∀ z, u ((x,i),z) ≤ t x) :
    Computes F (fun x => scan (s x) (fun i z => body ((x,i),z)) (n x))
      (fun x => a x + b x + (1 + n x*(t x+2))) := by
  obtain ⟨p,hp⟩ := step
  obtain ⟨q,hq⟩ := count
  obtain ⟨z,hz⟩ := init
  refine ⟨.seq (.pair (.pair .id q) z) (.loop p),fun x => ?_⟩
  let state := scan (s x) (fun i y => body ((x,i),y))
  have iter := iterations_bound p.run x state (t x) (n x)
    (fun i hi => ⟨(hp _).1,(hp _).2.trans (limit x i hi _)⟩)
  simp only [Code.run,(hq x).1,(hz x).1,Nat.zero_add]
  exact ⟨iter.1,Nat.add_le_add (Nat.add_le_add (hq x).2 (hz x).2) iter.2⟩

/-- Tabulation writes one element per iteration. Reads outside the
materialized segment return the explicitly supplied default. -/
def tab (base : Y) (n : ℕ) (f : ℕ → Y) : Mem Y :=
  fun i => if i < n then f i else base

@[simp] theorem tab_in (base : Y) {n i : ℕ} (f : ℕ → Y) (h : i < n) :
    tab base n f i = f i := by simp [tab,h]

@[simp] theorem tab_out (base : Y) {n i : ℕ} (f : ℕ → Y) (h : n ≤ i) :
    tab base n f i = base := by simp [tab,Nat.not_lt.mpr h]

theorem tab_succ (base : Y) (f : ℕ → Y) (n : ℕ) :
    store (tab base n f) n (f n) = tab base (n+1) f := by
  funext i
  by_cases e : i = n
  · subst i
    simp
  · rw [store_other _ _ e]
    unfold tab
    simp only [show i < n + 1 ↔ i < n by omega]

theorem Computes.tabulate {n a b t : X → ℕ} {base : X → Y}
    {f : X × ℕ → Y} (count : Computes F n a) (init : Computes F base b)
    (value : Computes F f (fun y => t y.1)) :
    Computes F (fun x => tab (base x) (n x) (fun i => f (x,i)))
      (fun x => a x + b x + 2 + n x * (t x + 3)) := by
  obtain ⟨q,hq⟩ := count
  obtain ⟨z,hz⟩ := init
  obtain ⟨p,hp⟩ := value
  let body : Code F ((X × ℕ) × Mem Y) (Mem Y) :=
    .seq (.pair (.pair .snd (.seq .fst .snd)) (.seq .fst p)) .put
  refine ⟨.seq (.pair (.pair .id q) (.seq z .empty)) (.loop body),fun x => ?_⟩
  let state := fun k => tab (base x) k (fun i => f (x,i))
  have e : (fun _ : ℕ => base x) = state 0 := by
    funext i
    simp [state]
  have iter := iterations_bound body.run x state (t x + 1) (n x) (by
    intro i _
    simp only [body,Code.run,Nat.zero_add,(hp (x,i)).1]
    exact ⟨tab_succ _ _ _,Nat.add_le_add_right (hp (x,i)).2 _⟩)
  simp only [Code.run,(hq x).1,(hz x).1,Nat.zero_add,e]
  have := (hq x).2
  have := (hz x).2
  have hi : (iterations body.run x (state 0) (n x)).2 ≤ 1 + n x * (t x+3) := iter.2
  exact ⟨iter.1,by omega⟩

abbrev Grid (F : Type) := Mem (Mem F)

def rectangle (n m : ℕ) (f : ℕ → ℕ → F) : Grid F :=
  tab (fun _ => 0) n (fun i => tab 0 m (f i))

omit [DecidableEq F] in
@[simp] theorem rectangle_in {n m i j : ℕ} (f : ℕ → ℕ → F) (hi : i < n) (hj : j < m) :
    rectangle n m f i j = f i j := by simp [rectangle,hi,hj]

theorem Fixed.rectangle {n m : X → ℕ} {f : (X × ℕ) × ℕ → F}
    (hn : Fixed F n) (hm : Fixed F m) (hf : Fixed F f) :
    ∃ C : ℕ, Computes F (fun x => NR53.rectangle (n x) (m x) (fun i j => f ((x,i),j)))
      (fun x => C * (n x + 1) * (m x + 1)) := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := Fixed.left (Y := ℕ) |>.seq hm
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := (Fixed.lit (F := F) (X := X × ℕ) 0)
  obtain ⟨e,he⟩ := (Fixed.lit (F := F) (X := X) 0).empty
  have row := hb.tabulate hd (t := fun _ => c) hc
  have grid := ha.tabulate he (t := fun x => b+d+2+m x*(c+3)) row
  refine ⟨a+b+c+d+e+7,grid.mono ?_⟩
  intro x
  ring_nf
  omega

end NR53
