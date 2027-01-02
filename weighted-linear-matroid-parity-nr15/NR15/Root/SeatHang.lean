import NR15.Root.SeatAdmitPay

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



open Schur
open NR15.Flag.Ordered.TF (emitted)
variable {B₀ : Wires.Result F} {C₀ : Wires.Flagged F} {P P₁ P₂ : Leads F}
  {i₀ : I} {ℓ : Lamp} {E : Sequence I F}

variable (s₁ : Stars K owner) (o₀ : AllOrNone owner T)
    {E₀ : Sequence T F} {q₁ : T → T → F} {out : Package F}
local notation "core" => Spine.owner o₀ (Stars.idem s₁)
local notation "raised" => List.map liftNote E₀

variable {r : Mem Bool} {p₁ : Mem ℤ}
  (less : ∀ j, e j < a)
  (code : ∀ k, r (e k) = χ k) (fee : ∀ k, p₁ (e k) = price k)

variable {l : Stack} {m₀ : Mem ℕ} {N : Finset ℕ}
open NR15.Flag.Merge (Source)

variable {x' : Desk} {y' : Rows I F} {v₀ : Batch F}
  (entry : Admitted K owner ρ e χ price b l₀ A v₀)

def item (a : ℕ) (v : Batch F) (j : ℕ) : Cell :=
  ((v.1.1,a,a+v.1.2.1),v.1.2.2 j)

def hang (v : Batch F) (x : Desk) :=
  scan x.2 fun i z => store z (x.1+i) (item x.1 v (v.1.2.1-1-i))

def raisedDesk (x : Desk) (v : Batch F) : Desk :=
  (x.1+v.1.2.1,hang v x v.1.2.1)

def higher (y : Rows I F) (a : ℕ) (A : Block I F) : Rows I F :=
  fun i => if h : i ∈ Ico a (a+A.length)
    then A[a+A.length-1-i]'(by have := mem_Ico.mp h; omega) else y i

theorem keep_first (x : Desk) (v : Batch F) (p : i < x.1) :
    (raisedDesk x v).2 i = x.2 i := by
  suffices ∀ n, hang v x n i = x.2 i from this _
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact (store_other _ _ (show i ≠ x.1+n by omega)).trans ih

theorem added (x : Desk) (v : Batch F) (m : i ∈ Ico x.1 (raisedDesk x v).1) :
    (raisedDesk x v).2 i = item x.1 v ((raisedDesk x v).1-1-i) := by
  obtain ⟨h,p⟩ := mem_Ico.mp m
  change i < x.1+v.1.2.1 at p
  suffices ∀ n, i < x.1+n → hang v x n i = item x.1 v (x.1+v.1.2.1-1-i) from this _ p
  intro n t
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hang,scan,← hang]
    by_cases d : i = x.1+n
    · rw [d,store_same,show x.1+v.1.2.1-1-(x.1+n)=v.1.2.1-1-n by omega]
    rw [store_other _ _ d,ih (by omega)]

theorem earlier (h : i < a) : higher y a A i = y i :=
  dite_eq_right (fun p => h.not_ge (mem_Ico.mp p).1)

theorem recorded (h : i ∈ Ico a (a+A.length)) :
    higher y a A i = A[a+A.length-1-i]'(by have := mem_Ico.mp h; omega) :=
  dite_eq_left h

theorem ticket_high (a : ℕ) (y : Rows I F) (A : Block I F) :
    tickets (higher y a A) a (a+A.length) = A := by
  apply List.ext_getElem
  · simp [tickets,listing_len]
  intro i m n
  have z : a+A.length-1-i ∈ Ico a (a+A.length) := mem_Ico.mpr (by omega)
  simp only [tickets,List.getElem_map,listing_get (Nat.le_add_right a A.length),recorded z]
  congr 1
  omega

end NR15.Root.Seat
