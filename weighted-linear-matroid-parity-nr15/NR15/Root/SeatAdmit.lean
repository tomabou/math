import NR15.Root.SeatDirect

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

theorem Safe.join (u : Safe e χ a b P) (v : Safe e χ b c P₁) :
    Safe e χ a c (Seat.join P P₁) := by
  refine ⟨u.ids,u.inc.trans v.inc,?_⟩
  intro d
  rw [join_at]
  exact (u.guard _).join (v.guard _) u.inc v.inc

theorem Lights.stay (u : Lights e χ price a b P ℓ f) (v : Safe e χ b c P₁) :
    Lights e χ price a c (join P P₁) ℓ f := by
  refine ⟨u.bound.trans_le v.inc,u.tint,?_⟩
  intro d g m s l
  rw [join_at,eval_joined,held (v.guard d) u.bound]
  exact u.loads _ _ _ s l

theorem Lights.after (u : Safe e χ a b P) (v : Lights e χ price b c P₁ ℓ f) :
    Lights e χ price a c (join P P₁) ℓ f := by
  refine ⟨v.bound,v.tint,?_⟩
  intro d g m s l
  rw [join_at,eval_joined]
  exact v.loads _ _ _ (fun j t => (held (u.guard d) (u.ids j)).trans (s _ t)) l

theorem Lights.cast {v : ↥S → F}
    (u : Lights (here S e) (here S χ) (here S price) a b P ℓ v) :
    Lights e χ price a b P ℓ (Schur.extend S v) := by
  refine ⟨u.bound,?_,?_⟩
  · intro j h
    by_cases m : j ∈ S
    · apply u.tint ⟨j,m⟩
      simpa [Schur.extend,m] using h
    exact (h (by simp [Schur.extend,m])).elim
  intro d g m z l
  rw [dot_cut (extend_on _ _),cut_extend]
  exact u.loads _ _ _ (fun j => z j.val) l

/-- Physical contribution of a subproblem. Rows are in testing order. -/
abbrev Link := (Lamp × Lamp) × Stack
abbrev Batch (F : Type) := (Bool × ℕ × Mem Link) × ℕ × Leads F
def pack (index : Bool) (len : ℕ) (v : Mem Link) (b : ℕ) (pre : Leads F) : Batch F :=
  ((index,len,v),b,pre)

structure Woven (e : I → ℕ) (owner : I → I) (χ : I → Bool) (price : I → ℤ)
    (a b : ℕ) (pre : Leads F) (z : Link) (w : Item I (Gate I F)) : Prop where
  inside : Lights e χ price a b pre z.1.1 w.1.1
  outside : Pin e χ price z.1.2 w.1.2
  print : Stack.Lists z.2 ((Wires.touched owner w.2).image e)

structure Admitted (K : Matrix I I F) (owner : I → I) (ρ : I → ℕ)
    (e : I → ℕ) (χ : I → Bool) (price : I → ℤ) (a : ℕ) (l : Section I F)
    (A : Block I F) (v : Batch F) : Prop where
  type : Typed K owner ρ l A
  safe : Safe e χ a v.2.1 v.2.2
  kind : v.1.1 = Seat.kind l
  len : v.1.2.1 = A.length
  row : ∀ i (m : i < A.length),
    Woven e owner χ price a v.2.1 v.2.2 (v.1.2.2 i) A[i]
  share : Seat.kind l = false → ∀ i < A.length, ∀ j < A.length,
    (v.1.2.2 i).1.2 = (v.1.2.2 j).1.2

end NR15.Root.Seat
