import NR15.Root.SeatInstall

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

variable (prior : Marked e owner χ price a b P x y)

include prior entry

theorem Admitted.previous (m : i ∈ posts) :
    Marks e owner χ price a v₀.2.1 (join P v₀.2.2) nx ny i := by
  have p := (mem_Ico.mp m).2
  have h := prior.each _ m
  constructor
  · rw [inbound,keep_first x v₀ p,earlier p]
    exact h.inside.stay entry.safe
  · rw [outbound,keep_first x v₀ p,earlier p]
    exact h.outside
  rw [label,keep_first x v₀ p,earlier p]
  exact h.print

theorem Admitted.more (m : i ∈ Ico x.1 (nx).1) :
    Marks e owner χ price a v₀.2.1 (join P v₀.2.2) nx ny i := by
  have h := entry.bound (x:=x)
  have p := h ▸ m
  have d := entry.row (x.1+A.length-1-i) (by have := mem_Ico.mp m; omega)
  constructor
  · rw [inbound,added x v₀ m,h,recorded p]
    exact d.inside.after prior.safe
  · rw [outbound,added x v₀ m,h,recorded p]
    exact d.outside
  rw [label,added x v₀ m,h,recorded p]
  exact d.print

theorem Admitted.marked :
    Marked e owner χ price a v₀.2.1 (join P v₀.2.2) nx ny := by
  refine ⟨prior.safe.join entry.safe,?_⟩
  intro i m
  obtain ⟨h,v⟩ := mem_Ico.mp m
  by_cases p : i < x.1
  · exact entry.previous prior (mem_Ico.mpr ⟨h,p⟩)
  exact entry.more prior (mem_Ico.mpr ⟨not_lt.mp p,v⟩)

abbrev Kit (F : Type) := Desk × ℕ × Leads F

def vacant (F : Type) [Field F] (a : ℕ) : Kit F :=
  ((2,fun _ => ((false,0,0),void)),a,baseCode F)

def accept (u : Kit F) (v : Batch F) : Kit F :=
  (raisedDesk u.1 v,v.2.1,join u.2.2 v.2.2)

def inked (K : Matrix I I F) (owner : I → I) (ρ : I → ℕ)
    (e : I → ℕ) (χ : I → Bool) (price : I → ℤ)
    (a : ℕ) (L : List (Section I F)) (u : Kit F) :=
  ∃ y, Fitted K owner ρ u.1 y 2 u.1.1 L ∧ Marked e owner χ price a u.2.1 u.2.2 u.1 y

omit prior entry

theorem vacant_inked (q : ∀ i, e i < a) :
    inked K owner ρ e χ price a [] (vacant F a) := by
  refine ⟨fun _ => ((0,0),∅), .nil _ le_rfl le_rfl,unused q,?_⟩
  intro i m
  exact ((mem_Ico.mp m).2.not_ge (mem_Ico.mp m).1).elim

theorem inked.step {u : Kit F} (t : inked K owner ρ e χ price a L u)
    (q : Admitted K owner ρ e χ price u.2.1 l₀ A v₀) :
    inked K owner ρ e χ price a (L++[l₀]) (accept u v₀) := by
  obtain ⟨y,p,h⟩ := t
  exact ⟨_,q.fit p,q.marked h⟩

end NR15.Root.Seat
