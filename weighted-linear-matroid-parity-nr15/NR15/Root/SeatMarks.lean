import NR15.Root.SeatCut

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

open Hubs
variable {m₀ : Mem ℕ} {list₁ : Mem ℤ} (store₀ : Stored K owner e χ v₁)
  (valid : TF.Valid K owner f ρ G e χ price (TF.request v₁ f₁ m₀ list₁ a d h))

structure Lights (e : I → ℕ) (χ : I → Bool) (price : I → ℤ)
    (a b : ℕ) (pre : Leads F) (lamp : Lamp) (v : I → F) : Prop where
  bound : lamp.1 < b
  tint : Hubs.MonoRow (tonesAt χ price) lamp.2 v
  loads : ∀ u g m, (∀ j, Lit u (χ j) → m (e j) = g j) → Lit u lamp.2.1 →
    evaluate (chooseCode pre u) m lamp.1 = g ⬝ᵥ v

structure Pin (e : I → ℕ) (χ : I → Bool) (price : I → ℤ) (lamp : Lamp) (v : I → F) : Prop where
  axis : ∃ k, lamp = (e k,χ k,price k) ∧ v = axis F k

structure Safe (e : I → ℕ) (χ : I → Bool) (a b : ℕ) (pre : Leads F) : Prop where
  ids : ∀ j, e j < a
  inc : a ≤ b
  guard : ∀ u, Guard a b (chooseCode pre u)

structure Marks (e : I → ℕ) (h : I → I) (χ : I → Bool) (price : I → ℤ)
    (a b : ℕ) (pre : Leads F) (x : Desk) (y : Rows I F) (i : ℕ) : Prop where
  inside : Lights e χ price a b pre (inbound x i) (y i).1.1
  outside : Pin e χ price (outbound x i) (y i).1.2
  print : Stack.Lists (label x i) ((Wires.touched h (y i).2).image e)

structure Marked (e : I → ℕ) (h : I → I) (χ : I → Bool) (price : I → ℤ)
    (a b : ℕ) (pre : Leads F) (x : Desk) (y : Rows I F) : Prop where
  safe : Safe e χ a b pre
  each : ∀ i ∈ Ico 2 x.1, Marks e h χ price a b pre x y i

variable {mem : Mem F} {ℓ : Lamp}

theorem held (h : Guard a b C) (q : i < a) :
    evaluate C mem i = mem i := by
  suffices ∀ n ≤ C.1, scan mem (fun j y => write y (C.2 j)) n i = mem i from this _ le_rfl
  intro n p
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,write,store_other _ _ (q.trans_le (h n p).1).ne]
    exact ih (by omega)

theorem Pin.lights (p : Pin e χ price ℓ f) (u : Safe e χ a b pre) :
    Lights e χ price a b pre ℓ f := by
  obtain ⟨k,rfl,rfl⟩ := p.axis
  refine ⟨(u.ids k).trans_le u.inc,?_,?_⟩
  · intro j q
    by_cases t : j = k
    · subst j; rfl
    exact (q (by simp [Skew.axis,t])).elim
  intro d g m z l
  rw [dot_axis]
  exact (held (u.guard _) (u.ids k)).trans (z _ l)

end NR15.Root.Seat
