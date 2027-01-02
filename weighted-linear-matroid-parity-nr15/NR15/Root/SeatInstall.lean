import NR15.Root.SeatHang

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

local notation "nx" => raisedDesk x v₀
local notation "ny" => higher y (Prod.fst x) A

structure Preserves (x : Desk) (y : Rows I F) (x' : Desk) (y' : Rows I F) : Prop where
  inc : x.1 ≤ x'.1
  old : ∀ i < x.1, x'.2 i = x.2 i
  past : ∀ i < x.1, y' i = y i

theorem preserves (x : Desk) (y : Rows I F) (A : Block I F) (v : Batch F) :
    Preserves x y (raisedDesk x v) (higher y x.1 A) :=
  ⟨Nat.le_add_right ..,fun _ => keep_first x v,fun _ => earlier⟩

variable (pres : Preserves x y x' y')
include pres

theorem Seated.keep (h : Seated K owner ρ x y a b l₀) :
    Seated K owner ρ x' y' a b l₀ := by
  obtain ⟨u,q,l⟩ := h.valid
  have k (i) (m : i ∈ Ico a b) := pres.old i ((mem_Ico.mp m).2.trans_le l)
  refine ⟨⟨u,q,l.trans pres.inc⟩,?_,?_,?_⟩
  · intro i m
    rw [k _ m]
    exact h.dots _ m
  · intro r i m j n
    rw [outbound,outbound,k _ m,k _ n]
    exact h.pair r _ m _ n
  have e : tickets y' a b = tickets y a b :=
    List.map_congr_left fun _ t => pres.past _ ((mem_Ico.mp (listing_mem.mp t)).2.trans_le l)
  rw [e]
  exact h.type

theorem Fitted.keep (h : Fitted K owner ρ x y a b L) : Fitted K owner ρ x' y' a b L := by
  induction h with
  | nil _ u v => exact .nil _ u (v.trans pres.inc)
  | cons h _ ih => exact .cons (h.keep pres) ih

omit pres
include entry
theorem Admitted.bound : (nx).1 = x.1+A.length := by simp only [raisedDesk,entry.len]

theorem Admitted.installed (h : 2 ≤ x.1) :
    Seated K owner ρ nx ny x.1 (nx).1 l₀ := by
  have z := entry.bound (x:=x)
  refine ⟨⟨h,Nat.le_add_right ..,le_rfl⟩,?_,?_,?_⟩
  · intro i m
    rw [added x v₀ m,item,entry.kind]
    rfl
  · intro q i m j n
    rw [outbound,outbound,added x v₀ m,added x v₀ n]
    obtain ⟨t,k⟩ := mem_Ico.mp m
    obtain ⟨p,u⟩ := mem_Ico.mp n
    exact entry.share q ((nx).1-1-i) (by omega) ((nx).1-1-j) (by omega)
  rw [z,ticket_high]
  exact entry.type

omit entry in
theorem Fitted.add (h : Fitted K owner ρ x y a b L) (t : Seated K owner ρ x y b c l₀) :
    Fitted K owner ρ x y a c (L ++ [l₀]) := by
  induction h with
  | nil => exact .cons t (.nil _ (t.valid.1.trans t.valid.2.1) t.valid.2.2)
  | cons h _ ih => exact .cons h (ih t)

theorem Admitted.fit (h : Fitted K owner ρ x y 2 x.1 L) :
    Fitted K owner ρ nx ny 2 (nx).1 (L ++ [l₀]) :=
  (h.keep (preserves x y A v₀)).add (entry.installed h.bounds.2.1)

end NR15.Root.Seat
