import NR15.Root.SeatAxis

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Seat
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Roll NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}


variable {Z Z' : List (Net.Token I F)} {t t' : Net.Token I F}
    {H : PathList I F} {Y₀ : Cards I (PathList I F)} {Y₁ : Real I (PathList I F)}
    {Q₁ : Real I (Gate I F)} {M₁ : Set (I → F)} {l₀ : Section I F} {U₁ : List I}

variable {x : Desk} {y : Rows I F} {q₀ : Bool × ℤ}
local notation "venue" => rack x y q₀
local notation "posts" => Ico 2 (Prod.fst x)

variable (a₀ : Aligned x y)

variable {L L' : List (Section I F)} {A A' : Block I F}


variable (seat : Seated K owner ρ x y a b l₀)
  (fit : Fitted K owner ρ x y a b L) (rules : OrderedParts K owner n S L ∅)
local notation "block₀" => tokens y a b
local notation "trial₀" => tickets y a b

variable (whole : Fitted K owner ρ x y a x.1 L)
  (full : Fitted K owner ρ x y 2 x.1 L)

open Schur
variable (s₁ : Stars K owner) (fill : Saturated K owner f)

variable {lo hi : ℕ} {g₁ : Stack} {o : Mem ℕ}

def drum (x : Desk) (a b : ℕ) : Stack :=
  (b-a,tab 0 (b-a) fun i => (outbound x (b-1-i)).1)

def scanTime (l : Stack) (k : ℕ) :=
  scan (fun _ => 0) (fun i m => store m (l.2 i) (k+i))

def times (l : Stack) (k : ℕ) := scanTime l k l.1
def reports (x : Desk) (a b : ℕ) := (drum x a b,times (drum x a b) (x.1-b))

variable {M : Finset ℕ}

theorem scan_at (p : Stack.Lists g₁ M) (m : i < n) (u : n ≤ g₁.1) :
    scanTime g₁ k n (g₁.2 i) = k+i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change store (scanTime g₁ k n) (g₁.2 n) (k+n) (g₁.2 i) = _
    by_cases t : i = n
    · subst i; rw [store_same]
    have h : g₁.2 i ≠ g₁.2 n :=
      fun e => t (p.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) e)
    rw [store_other _ _ h,ih (by omega) (by omega)]

theorem cold (g : Stack) (k : ℕ) : Cold g (times g k) := by
  intro i q
  suffices ∀ n ≤ g.1, scanTime g k n i = 0 from this _ le_rfl
  intro n h
  induction n with
  | zero => rfl
  | succ n ih =>
    change store (scanTime g k n) (g.2 n) (k+n) i = _
    have p : i ≠ g.2 n := fun e => q (mem_image.mpr ⟨_,mem_range.mpr h,e.symm⟩)
    rw [store_other _ _ p,ih (by omega)]

theorem times_at (p : Stack.Lists g₁ M) (m : i < g₁.1) : times g₁ k (g₁.2 i) = k+i :=
  scan_at p m le_rfl

abbrev Parcel := Desk × ℕ × ℕ

def ask (u : Parcel) := reports u.1 u.2.1 u.2.2
def work (u : Parcel) := u.2.2 - u.2.1

theorem quick_ask : Quick F work ask := by
  have d := Index.tabQuick (show Fixed F work by circuit)
    (show Fixed F (fun _ : Parcel => (0:ℕ)) by circuit)
    (show Fixed F (fun w : Parcel × ℕ => (outbound w.1.1 (w.1.2.2-1-w.2)).1) by circuit)
  have z : Quick F work (fun x => drum x.1 x.2.1 x.2.2) :=
    (Quick.fixed work (by circuit)).pair d
  have u : Quick F (fun x : Parcel × Stack => work x.1)
      (fun x => scanTime x.2 (x.1.1.1-x.1.2.2) (work x.1)) :=
    payScan (by circuit) (by circuit)
      (show Fixed F (fun x : ((Parcel × Stack) × ℕ) × Mem ℕ =>
        store x.2 (x.1.1.2.2 x.1.2) (x.1.1.1.1.1-x.1.1.1.2.2+x.1.2)) by circuit)
      (Quick.unit _) (fun _ => by simp)
  exact z.pair (z.step u)

end NR15.Root.Seat
