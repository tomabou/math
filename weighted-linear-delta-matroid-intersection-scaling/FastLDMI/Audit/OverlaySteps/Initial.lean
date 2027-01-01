import FastLDMI.Audit.OverlaySteps.Load

/-! No separate charged operation is required for the initial timestamp
table. It is identical to the rank-level zero vector of HI.Code.start,
which is built in the very same pass. -/
namespace FastLDMI.Audit.OverlaySteps
open HI HI.Code LDMI Format
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]
local notation "W" => V T I R
local notation "U" => Axes T I
local notation "J" => Mat U K
set_option maxHeartbeats 500000

def zeros :=
  Plan.tab .vertex (Cell.op (A := J × W) (z := z) (K := K) .zNat)

/-- Write each physical input cell and one initial zero vector. The
same row directory supplies both initial handles. At equal timestamps
the entry fetch always uses the row. -/
def boot (A : J) (tmp : W → W → K) (stale : W → ℕ) : Log (Overlay W K) :=
  let table := fill z.axis (fun i =>
    fill z.axis (fun j => (Realize.load z K).run ((A,i),j)) (tmp i)) tmp
  let zero := fill z.axis (fun _ => (⟨0,[.literal]⟩ : Log ℕ)) stale
  ⟨⟨0,zero.value,table.value,table.value⟩,table.tape ++ zero.tape⟩

theorem boot_exact (A : J) (tmp : W → W → K) (stale : W → ℕ) :
    (boot z K A tmp stale).value = Overlay.start (initializeTable (R := R) A) ∧
    (boot z K A tmp stale).time = (loadTable z K).time A + (zeros z K).time A := by
  let g := fun i j => (Realize.load z K).run ((A,i),j)
  let b := fun i => fill z.axis (g i) (tmp i)
  let zero := fun _ : W => (⟨0,[.literal]⟩ : Log ℕ)
  obtain ⟨v,t⟩ := fill_exact z.axis b tmp
  obtain ⟨v₀,t₀⟩ := fill_exact z.axis zero stale
  have u : (fun i => (b i).value) = initializeTable (R := R) A := by
    funext i j
    unfold b
    rw [(fill_exact z.axis (g i) (tmp i)).1]
    exact (Realize.load z K).value ((A,i),j)
  have s : (fun i => (b i).time) = (fun i =>
      visit z.axis.indices (fun j => (loadEntry z K).time ((A,i),j))) := by
    funext i
    rw [show (b i).time = _ from (fill_exact z.axis (g i) (tmp i)).2]
    congr 1
    funext j
    exact (Realize.load z K).time ((A,i),j)
  rw [u] at v
  rw [s] at t
  change (⟨0,(fill z.axis zero stale).value,(fill z.axis b tmp).value,
    (fill z.axis b tmp).value⟩ : Overlay W K) = _ ∧
    ((fill z.axis b tmp).tape ++ (fill z.axis zero stale).tape).length = _
  rw [v,v₀,List.length_append]
  exact ⟨rfl,congrArg₂ Nat.add t t₀⟩

theorem boot_live (A : J) (tmp : W → W → K) (stale : W → ℕ) :
    (boot z K A tmp stale).value.Represents (initializeTable (R := R) A) ∧
    (boot z K A tmp stale).value.stamp = (fun _ => 0) := by
  rw [(boot_exact z K A tmp stale).1]
  exact ⟨Overlay.initial _,rfl⟩

/-- The two initialization scans appear as paid children in the actual
`start` call. The same start allocates the initial level vector. -/
theorem paid_start (A : J) (tmp : W → W → K) (stale : W → ℕ) :
    (boot z K A tmp stale).time ≤ (HI.Code.start z K).time A := by
  rw [(boot_exact z K A tmp stale).2]
  simp only [HI.Code.start,zeros,Plan.cap,Plan.use,Plan.seq,Plan.pair]
  omega

end FastLDMI.Audit.OverlaySteps
