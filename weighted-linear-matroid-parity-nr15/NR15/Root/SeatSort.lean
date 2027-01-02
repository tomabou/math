import NR15.Root.SeatOffer
import NR15.Flag.MergeIds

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

def keys (l : Stack) (m : Mem ℕ) := tab (0:ℤ) l.1 fun i => -(m (l.2 i) : ℤ)
def byRank (l : Stack) (m : Mem ℕ) :=
  (NR15.Flag.Merge.output (l,keys l m)).1
def omitSelf (l : Stack) (k : ℕ) :=
  Spine.picked l (fun j => !decide (j = k))
def fingers (l : Stack) (m : Mem ℕ) (k : ℕ) := byRank (omitSelf l k) m

theorem upon {s : Source} (h : Stack.Lists s.1 N) :
    Stack.Lists (NR15.Flag.Merge.output s).1 N := by
  refine ⟨?_,h.2⟩
  ext i
  constructor
  · intro m
    obtain ⟨j,u,rfl⟩ := mem_image.mp m
    have q : j < s.1.1 := mem_range.mp u
    rw [NR15.Flag.Merge.at_sorted q]
    exact h.get ((NR15.Flag.Merge.perm _ _).inside _ q)
  intro m
  obtain ⟨j,u,rfl⟩ := h.exists m
  exact mem_image.mpr ⟨_,mem_range.mpr (NR15.Flag.Merge.inv (s:=s) u).1,
    NR15.Flag.Merge.align u⟩

theorem down (l : Stack) (m : Mem ℕ) (q : j < l.1) (w : i ≤ j) :
    m ((byRank l m).2 j) ≤ m ((byRank l m).2 i) := by
  let x : Source := (l,keys l m)
  have d := NR15.Flag.Merge.up (keys l m) l.1 i j (Nat.zero_le _) w q
  have k : NR15.Flag.Merge.Perm l.1 (NR15.Flag.Merge.lookup x) := NR15.Flag.Merge.perm _ _
  change keys l m (NR15.Flag.Merge.lookup x i) ≤ keys l m (NR15.Flag.Merge.lookup x j) at d
  dsimp only [keys] at d
  rw [tab_in _ _ (k.inside _ (w.trans_lt q)),tab_in _ _ (k.inside _ q)] at d
  change m ((NR15.Flag.Merge.output x).1.2 j) ≤ m ((NR15.Flag.Merge.output x).1.2 i)
  rw [NR15.Flag.Merge.at_sorted q,NR15.Flag.Merge.at_sorted (w.trans_lt q)]
  exact_mod_cast neg_le_neg_iff.mp d

theorem without (h : Stack.Lists l (S.image e)) (u : Function.Injective e) (k : I) :
    Stack.Lists (omitSelf l (e k)) ((S.erase k).image e) := by
  have z := Chain.take_lists h (fun i => !decide (i = e k))
  have a : (S.erase k).image e = (S.image e).filter (fun i => !decide (i = e k)) := by
    rw [image_erase u]
    ext
    simp [and_comm]
  rw [a]; exact z

end NR15.Root.Seat
