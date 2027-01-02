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

def baseCode (F : Type) [Field F] : Leads F := (Loom.empty F,Loom.empty F)
def ray (r : Mem Bool) (p : Mem ℤ) (h i : ℕ) : Link :=
  ((lampAtName r p h,lampAtName r p i),Stack.push Stack.zero i)

def star (F : Type) [Field F] (r : Mem Bool) (p : Mem ℤ) (h a : ℕ)
    (l : Stack) : Batch F :=
  pack true l.1 (tab void l.1 (fun j => ray r p h (l.2 j))) a (baseCode F)
def direct (F : Type) [Field F] (r : Mem Bool) (p : Mem ℤ) (h a : ℕ)
    (m : Mem ℕ) (l : Stack) := star F r p h a (fingers l m h)

include less
theorem unused : Safe e χ a a (baseCode F) := by
  refine ⟨less,le_rfl,?_⟩
  rintro (_|_) <;> exact guard_empty _ _

include code fee
theorem direct_row (d : UnitStar owner j₀ S) (m : i₀ ∈ S) (u : i₀ ≠ j₀) :
    Woven e owner χ price a a (baseCode F)
      (ray r p₁ (e j₀) (e i₀)) (rowArm F j₀ i₀) := by
  have p (k : I) : Pin e χ price (lampAtName r p₁ (e k)) (axis F k) :=
    ⟨k,by simp [lampAtName,code,fee],rfl⟩
  refine ⟨(p _).lights (unused less),p _,?_⟩
  have h : Wires.touched owner {j₀,i₀} = {i₀} := by
    ext i
    simp only [Wires.touched,mem_filter,mem_insert,mem_singleton]
    have x := (d.2 _).mp m
    have y := d.1
    grind
  change Stack.Lists (Stack.push Stack.zero (e i₀)) ((Wires.touched owner {j₀,i₀}).image e)
  rw [h]
  simp [Stack.Lists,Stack.push,Stack.zero,RangeCheck.support]

theorem direct_star (d : Arms owner ρ S j₀ U₁) (v : Refers e l U₁) :
    Admitted K owner ρ e χ price a (.second S j₀)
      (U₁.map (rowArm F j₀)) (star F r p₁ (e j₀) a l) := by
  refine ⟨.star d,unused less,rfl,v.1.trans (List.length_map _).symm,?_,fun q => by cases q⟩
  intro i h
  have y : i < U₁.length := h.trans_eq (List.length_map _)
  dsimp only [star,pack]
  rw [tab_in _ _ (y.trans_eq v.1.symm),List.getElem_map,v.2 i y]
  obtain ⟨p,q⟩ := (d.all _).mp (List.getElem_mem y)
  exact direct_row less code fee d.star p q

theorem direct_admitted (inj : Function.Injective e) (d : UnitStar owner j₀ S)
    (s : Stack.Lists l (S.image e)) (rank : ∀ i, m₀ (e i) = ρ i) (b : Ranked owner ρ) :
    ∃ A, Admitted K owner ρ e χ price a (.second S j₀)
      A (direct F r p₁ (e j₀) a m₀ l) := by
  obtain ⟨u,q,p⟩ := ranked_arms s inj d rank b
  exact ⟨_,direct_star less code fee p q⟩

end NR15.Root.Seat
