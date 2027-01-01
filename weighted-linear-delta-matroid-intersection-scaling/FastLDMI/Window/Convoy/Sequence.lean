import FastLDMI.Window.Convoy.Book

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Convoy
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry Recode Dock
variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {h : Axes T I → Bool}
  {β : MM.Bank} {ε γ : ℝ}
open scoped Classical

variable {U : Type} [Fintype U] [DecidableEq U] {w : W}
    {C : Finset (Axes T I)} {e : U → Axes T I} {g : Axes T I → U}
    {s : Finset U} {v : Axis U} {p : U} {Y₀ : Store U K} {H H₀ : Polar.Change U K}
    {A₀ : Matrix U U K} {κ m b r : ℕ} {j₀ : ℤ}
    {y₀ : Numeric.Face T I K} {α : I → ℤ} {f : Tier.Install.Snapshot T I K}
    {data : LDMI.Check.Data T I} {order : List W}
    {Q : Arbor.Input (Axes T I) K}

variable [DecidableEq K] {w₀ : Axis W} {v₀ : Axis (Axes T I)} {t₀ : Axis T} {i₀ : Axis I}
open Shelf

variable {w₁ : W} {d₀ : W → ℕ} {q : W → Option ℕ}

variable [Fintype W]

variable {o : Ship.Packet (Axes T I) K} {X₀ X₁ X₂ : Matrix (Axes T I) (Axes T I) K}
  {Y : Store (Axes T I) K} {F₀ : Finset W}
open Ship

variable {jobs : W → Option (Ship.Packet (Axes T I) K)} {l₀ : List W}

def seq (v : Axis (Axes T I)) (x : Store (Axes T I) K) (F : Finset W)
    (jobs : W → Option (Packet (Axes T I) K)) : List W → Result (Store (Axes T I) K)
  | [] => ⟨x,steps [.read,.jump,.write]⟩
  | w::l =>
    let z := seq v x F jobs l
    let p := if w ∈ F then jobs w else none
    match p with
    | none => ⟨z.value,z.cost+steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.write]⟩
    | some o =>
      let r := Tiles.attach v o z.value
      ⟨r.value,z.cost+r.cost+steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.read,.read,.read,.read,.read,.write,.write,.write,.write]⟩

theorem seq_ok (q₀ : Start B D S x X n) (k : F ⊆ B.verts) (p : B.Independent F)
    (e : Global.picked m B D S.live F)
    (legal : (twice B).Legal (double σ))
    (s : AllJobs B D S F σ x X n v₀ jobs γ ε N m) (d : l₀.Nodup) :
    let r := seq v₀ x F jobs l₀
    let J := l₀.toFinset ∩ F
    ∃ X₂, Current B D S F J σ x r.value X X₂ n m ∧
      r.cost ≤ 3+20*l₀.length+∑ i ∈ J, Tiles.allowance γ ε N m (Distance.size B D i) := by
  induction l₀ with
  | nil =>
    simp only [List.toFinset_nil,empty_inter,List.length_nil,sum_empty]
    exact ⟨_,begin_run q₀ k,le_rfl⟩
  | cons w l ih =>
    obtain ⟨h,r⟩ := List.nodup_cons.mp d
    obtain ⟨M,h₀,h₁⟩ := ih r
    simp only [List.toFinset_cons,List.length_cons]
    rw [seq]
    by_cases j : w ∈ F
    · have t : w ∉ l.toFinset ∩ F := fun y => h (List.mem_toFinset.mp (mem_inter.mp y).1)
      obtain ⟨o,w₁,a⟩ := s w j
      rw [insert_inter_of_mem j,if_pos j,w₁,sum_insert t]
      obtain ⟨L,u₀,u₁⟩ := add q₀ k p e legal h₀ j t a
      refine ⟨L,u₀,?_⟩
      change (seq v₀ x F jobs l).cost+(Tiles.attach v₀ o (seq v₀ x F jobs l).value).cost+20 ≤ _
      omega
    rw [insert_inter_of_notMem j,if_neg j]
    refine ⟨M,h₀,?_⟩
    change (seq v₀ x F jobs l).cost+12 ≤ _
    omega

end Convoy

end
end FastLDMI.Gliding
