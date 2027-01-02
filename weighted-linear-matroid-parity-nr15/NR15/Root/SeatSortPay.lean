import NR15.Root.SeatRoster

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

abbrev Pack := Stack × Mem ℕ × ℕ
def keyed (v : Pack) := omitSelf v.1 v.2.2
def index (v : Pack) := fingers v.1 v.2.1 v.2.2
def cost (v : Pack) := (v.1.1+2)*(logFactor v.1.1+1)

theorem quick_keyed : Quick F (fun x : Pack => x.1.1) keyed :=
  Stack.paid_take (fun x => x) (show Fixed F (fun x : Pack => x.1) by circuit)
   (show Fixed F (fun x : Pack × ℕ => !decide (x.2=x.1.2.2)) by circuit)
   (Quick.unit _) (fun _ => by simp)

theorem quick_scores :
    Quick F (fun x : Pack × Stack => x.2.1) (fun x => keys x.2 x.1.2.1) :=
  Index.tabQuick (by circuit) (by circuit)
    (show Fixed F (fun x : (Pack × Stack) × ℕ =>
      -(x.1.1.2.1 (x.1.2.2 x.2) : ℤ)) by
      have h := Fixed.var (F:=F) (X:=(Pack × Stack) × ℕ)
      simpa using ((Fixed.int 0).minus ((h.fst.fst.snd.fst.get (h.fst.snd.snd.get h.snd)).asInt)))

theorem key_len (x : Pack) : (keyed x).1 ≤ x.1.1 := Stack.take_len ..

theorem index_cost (x : Pack) : x.1.1 ≤ cost x :=
  (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem quick_index : Quick F cost index := by
  let j := fun x : Pack => (x,keyed x)
  have p := Roll.gather (quick_keyed (F:=F)) index_cost
  have v : Quick F cost j := (Quick.fixed _ (by circuit)).pair p
  have u := Paid.seq v (quick_scores.app (a:=j) (Quick.unit cost) (fun x =>
    le_trans (Nat.cast_le.mpr ((key_len x).trans (index_cost x)))
      (le_add_of_nonneg_right zero_le_one)))
  let s := fun x : Pack => ((keyed x,keys (keyed x) x.2.1) : Source)
  refine (Paid.seq (p.pair u)
    ((NR15.Flag.Merge.paid_output (F:=F) (z:=s)).mono (fun i => ?_))).fst
  change NR15.Flag.Merge.price (keyed i).1 ≤ (cost i : ℝ) + 1
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  unfold cost NR15.Flag.Merge.price
  push_cast
  gcongr
  · exact key_len i
  exact logFactor_mono (key_len i)

end NR15.Root.Seat
