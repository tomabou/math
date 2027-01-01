import FastLDMI.DTree.Toll

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

variable {x : Ends T} {X : Traverse.State (Axes T I) K}
    {q : Processor K} {d N : ℕ} {R : ℝ} {exec : Inquiry (Axes T I) K}
    {φ : Axes T I → ℕ} {u : Registry (name u₀.m)}

/-! # Executing the top-level node with its extra two rows -/

theorem directory (s : Seat A c U p w P u₀.toBed M) (v : Index (Axes T I))
    (a : z.stage k = beginFrom u₀ Y) (f : Flags J φ) :
    let u := (Registry.build v u₀.m id φ k).value
    Port.hub u.head = u₀.m ∧ Assigned z k id u ∧ Registry.Active J k id u := by
  obtain ⟨b,m⟩ := s.sheet.heads (Span.all _)
  have t := Registry.head_at (G:=u₀.m) v id φ k (fun i => ⟨b i,m i⟩)
  refine ⟨funext fun i => t (name u₀.m i),?_,Registry.active _ _ _ f le_rfl⟩
  intro j
  constructor
  change Span ((z.stage k).part (id ((Registry.build v u₀.m id φ k).value.head j).val)) _
  rw [t,a]
  exact ⟨Subtype.val_injective,fun i => congrArg Subtype.val i.property,
    fun i y => ⟨⟨i,Subtype.ext y⟩,rfl⟩⟩

def pressed (q : Processor K) (exec : Inquiry (Axes T I) K) (v : Index (Axes T I))
    (u₀ : Store (Axes T I) K) (u : Registry (name u₀.m)) (h : Axes T I)
    (B : Matrix (Axes T I) (Axes T I) K) (E : Matrix Bool Bool K)
    (F : Matrix Bool (Axes T I) K) : Result (Answer (Axes T I) K) :=
  q v u.labels u.head E F B u.busy h (subcalls exec id u)

set_option maxHeartbeats 500000 in
theorem pressed_ok (s : Seat A c U p w P u₀.toBed M)
    (eng : Engine K q N d R) (n : Fintype.card (Axes T I) ≤ N) (ok : admissible s x)
    (a : z.stage k = beginFrom u₀ Y) (l : k ≤ Fintype.card (Axes T I))
    (v : Index (Axes T I)) (h : Axes T I) (head : Port.hub u.head = u₀.m)
    (dirs : Assigned z k id u) (active : Registry.Active J k id u)
    (resp : Responds z σ le_rfl R d exec) :
    let B := tight u₀.q u₀.B
    let y := pressed q exec v u₀ u h B (edge x B) (rows x B)
    Ticket z σ u₀ Y x y.value.chosen ∧
    ((y.cost + extras (small (name u₀.m)) (Fintype.card (Axes T I)) 0 : ℕ):ℝ) ≤
      R * (allowance d (Fintype.card (Axes T I)) y.value.chosen.card
        (portion volume J k id) (portion area J k id):ℝ) := by
  intro B y
  have alt : Alt B := tight_alt (s.sheet.alt (Span.all _)) _
  let post := requires z σ le_rfl id u.head (x = none)
  let fee := price R d J k id (name u₀.m)
  obtain ⟨j,t,f⟩ := eng.exec (a:=u.head) (F:=rows x B) (w:=u.busy) (post:=post)
    (fee:=fee) (ask:=subcalls exec id u) n v u.labels h (edge_alt alt x) alt
    (offered s ok head) (x = none) (holds _ _) (calls_paid dirs resp _)
    (defaults dirs active eng.large _ _) (hollows dirs active _ _)
  exact ⟨ticket s ok a dirs t,allowance_ok active h l t.chosen eng.large f⟩

end Root

end
end FastLDMI.DTree
