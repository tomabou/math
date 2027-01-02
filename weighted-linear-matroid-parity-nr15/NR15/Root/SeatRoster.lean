import NR15.Root.SeatSort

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

def Refers (e : I → ℕ) (l : Stack) (U : List I) :=
  l.1 = U.length ∧ ∀ i (u : i < U.length), l.2 i = e U[i]

variable (s : Stack.Lists l (S.image e)) (inj : Function.Injective e)

include s inj
theorem denote :
    ∃ U₁ : List I, Refers e l U₁ ∧ ∀ i, i ∈ U₁ ↔ i ∈ S := by
  choose f m d using (fun i : Fin l.1 => mem_image.mp (s.get i.isLt))
  refine ⟨List.ofFn f,⟨(List.length_ofFn).symm,fun j h => ?_⟩,fun i => ?_⟩
  · rw [List.getElem_ofFn]
    exact (d ⟨j,by simpa using h⟩).symm
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨j,rfl⟩
    exact m j
  intro v
  obtain ⟨j,u,q⟩ := s.exists (mem_image_of_mem e v)
  exact ⟨⟨j,u⟩,inj ((d _).trans q)⟩

theorem ranked_arms (d : UnitStar owner j₀ S) (rank : ∀ i, m₀ (e i) = ρ i)
    (b : Ranked owner ρ) :
    ∃ U₁ : List I, Refers e (fingers l m₀ (e j₀)) U₁ ∧ Arms owner ρ S j₀ U₁ := by
  let q := omitSelf l (e j₀)
  have t : Stack.Lists (byRank q m₀) ((S.erase j₀).image e) :=
    upon (s:=(q,keys q m₀)) (without s inj _)
  obtain ⟨U,r,v⟩ := denote t inj
  refine ⟨U,r,d,fun i => (v i).trans (by simp [and_comm]),?_,b⟩
  rw [List.pairwise_iff_getElem]
  intro i j m n p
  have y := down q m₀ (n.trans_eq r.1.symm) p.le
  rw [r.2 i m,r.2 j n,rank,rank] at y
  refine ⟨y,fun z => p.ne (t.inj (mem_range.mpr (m.trans_eq r.1.symm))
    (mem_range.mpr (n.trans_eq r.1.symm)) ?_)⟩
  rw [r.2 _ m,r.2 _ n,z]

end NR15.Root.Seat
