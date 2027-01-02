import NR15.Root.SeatCast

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

def lampAtName (r : Mem Bool) (p : Mem ℤ) (k : ℕ) : Lamp :=
  (k,r k,p k)
def void : Link := (((0,false,0),(0,false,0)),Stack.zero)
def unitRow (v : Wires.Flagged F) (s : Lamp) (j : ℕ) : Link :=
  ((names v.1 j,s),Wires.arms v j)
def adopt (v : Wires.Flagged F) (s : Lamp) : Batch F :=
  pack false (Wires.len v.1) (tab void (Wires.len v.1) (unitRow v s))
    (Wires.next v.1) (parallel v.1)
def compile (out : Package F) (r : Mem Bool) (p : Mem ℤ) (k : ℕ) :=
  adopt out.1 (lampAtName r p k)

include s₁ o₀ less code fee
theorem offered
    (u : Accepted (within T K) core (cut T f) (here T ρ) ∅ (here T χ) E₀)
    (z : Wires.Correct (here T e) (here T χ) (here T price) a E₀ out.1.1)
    (q : Wires.Reach (here T e) core E₀ out.1) (i : I) :
    Admitted K owner ρ e χ price a (.first T i f)
      ((raised).map (rename (frame (axis F i)))) (compile out r p₁ (e i)) := by
  have l : ((raised).map (rename (frame (axis F i)))).length = E₀.length := by simp
  refine ⟨lower s₁ o₀ u i,safe_cast z less,rfl,z.size.trans l.symm,?_,?_⟩
  · intro j m
    have v := m.trans_eq l
    have b := v.trans_eq z.size.symm
    dsimp only [compile,adopt,pack]
    rw [tab_in _ _ b,List.getElem_map,List.getElem_map]
    refine ⟨(output_lights z (fun j => less j.val) v).cast,⟨i,?_,rfl⟩,?_⟩
    · simp only [unitRow,lampAtName,code,fee]
    change Stack.Lists _ ((Wires.touched owner (castOut E₀[j].2)).image e)
    rw [touched_cast s₁ o₀]
    exact q.support j v
  intro _ j m k n
  dsimp only [compile,adopt,pack]
  rw [tab_in _ _ (m.trans_eq (l.trans z.size.symm)),tab_in _ _ (n.trans_eq (l.trans z.size.symm))]
  rfl

end NR15.Root.Seat
