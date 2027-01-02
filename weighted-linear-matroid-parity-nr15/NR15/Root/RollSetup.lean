import NR15.Root.RollAssembly

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Roll
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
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

/-- A layout, physical problem, two precompiled probe circuits,
and the trial order, before the call. -/
abbrev File (F : Type) := ((Strip × Vista) × (Seed F × Mem F × Leads F)) ×
  ((ℕ × ℕ × ℕ) × Stack × Mem ℕ) × (Mem (ℕ × ℕ) × ℕ × ℕ) × Mem Stack

def file (z : Strip) (y : Vista) (v : Seed F) (f : Mem F) (P : Leads F) (h n a : ℕ)
    (g : Stack) (o : Mem ℕ) (order : Mem (ℕ × ℕ)) (p q : ℕ) (M : Mem Stack) :
    File F := (((z,y),v,f,P),((h,n,a),g,o),(order,p,q),M)

def project (x : File F × Mem F × Grid F) : File F × Lens F :=
  (x.1,x.1.1.1.1,x.1.1.1.2,x.2)

def requestKit (x : (File F × Copy F) × Lineup F) :=
  let z := x.1.1
  let line := x.2
  requisition line.1 (wire z.1.1.1) z.2.1.1.2.2 z.2.1.2.1 z.2.1.2.2
    z.2.1.1.2.1 line.2.1 z.2.2.1.1 z.2.2.1.2.1 z.2.2.1.2.2 line.2.2 z.1.2.2.2 z.2.2.2

def setup (F : Type) [Field F] [DecidableEq F] : Job F (File F) (Requisition F) :=
  ((packetJob F).along (fun x => x.1.2) (by circuit)).seq <|
    (Job.step project (by circuit)).seq <|
      ((Job.cycle (viewLine F)).along (fun x => ((x.2,size x.2.1),blank F)) (by circuit)).seq <|
        (Job.step (fun x => (x.1.1,x.1.2,x.2)) (by circuit)).seq <|
          ((assembly F).along (fun x => (x.1.2.1.1.1,x.2)) (by circuit)).seq <|
            Job.step requestKit (by circuit)

variable {z₀ : Strip} {y : Vista} {g₁ : Stack} {o : Mem ℕ} {order : Mem (ℕ × ℕ)} {M : Mem Stack}
    (store₀ : Stored K owner e χ v₁)
local notation "infile" => file z₀ y v₁ f₁ pre h n b g₁ o order p q M
local notation "raw₀" => ((z₀,y,packet v₁ f₁ pre) : Lens F)

def setupCost (P : Leads F) (z : Strip) (y : Vista) (n m : ℕ) :=
  packetCost P n m + digitCost z y (size z) + size z + (large y).2 + 1

include store₀
set_option maxHeartbeats 1600000 in
theorem setup_run :
    (setup F).Runs infile (requestKit ((infile,raw₀,make raw₀),packaged h raw₀))
      (setupCost pre z₀ y (Fintype.card I) (dark χ univ).card) := by
  let l := setupCost pre z₀ y (Fintype.card I) (dark χ univ).card
  have u : packetCost pre (Fintype.card I) (dark χ univ).card ≤ l := by unfold l setupCost; omega
  have v : digitCost z₀ y (size z₀) ≤ l := by unfold l setupCost; omega
  have t : scale (raw₀,make raw₀) + 1 ≤ l := by
    change size z₀ + (large y).2 + 1 ≤ _
    unfold l setupCost
    omega
  have pl : 0 < l := (Nat.succ_pos _).trans_le t
  exact ⟨(infile,packet v₁ f₁ pre),⟨rfl,Job.mono _ (packet_run store₀ pre) u⟩,
    (infile,raw₀),⟨rfl,pl⟩,
    ((infile,raw₀),make raw₀),⟨rfl,Job.mono _ (view_trace raw₀ (size z₀)).run v⟩,
    (infile,raw₀,make raw₀),⟨rfl,pl⟩,
    ((infile,raw₀,make raw₀),packaged h raw₀),⟨rfl,Job.mono _ (assemble_run _ _) t⟩,
    rfl,pl⟩

end NR15.Root.Roll
