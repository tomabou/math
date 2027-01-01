import FastLDMI.Gate.Reply

/-! # The ordered sequence of results, including all repeated requests -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Gate
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Listing (atLabel)
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 580000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Roster.Transcript n x y K}


open ServiceSteps
open Audit.DemandTrace (request)

theorem pairwise_map {A B : Type*} {R : A → B → Prop} {f : A → B}
    {l : List A} (h : ∀ i ∈ l, ∀ b, R i b ↔ b = f i) (v : List B) :
    List.Forall₂ R l v ↔ v = l.map f := by
  induction l generalizing v with
  | nil =>
    constructor
    · intro e
      cases e
      rfl
    · rintro rfl
      exact .nil
  | cons i l ih =>
    have e := h i (.head l)
    have g := ih (fun j hj => h j (.tail i hj))
    constructor
    · intro m
      obtain ⟨b,u,d,t,rfl⟩ := List.forall₂_cons_left_iff.mp m
      rw [(e b).mp d,(g _).mp t,List.map_cons]
    · rintro rfl
      exact .cons ((e _).mpr rfl) ((g _).mpr rfl)

/-- The procedures are evaluated on the operands in the code, in order. -/
def Replies (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (w : List (Op n x y K)) (v : List Evaluation) : Prop :=
  List.Forall₂ (reply a test n x y) (invocations w) v

theorem replies {w : List (Op n x y K)} (h : Authentic a test n x y w)
    (v : List Evaluation) :
    Replies a test n x y w v ↔ v = (invocations w).map (method a test n x y) :=
  pairwise_map (agreed h) v

/-- Replacing the totalized calls by procedure executions preserves the entire bill. -/
structure Processed (a : IntegerAlgorithm) (test : ZeroOracle z)
    (n x y : ℕ) (w : List (Op n x y K)) : Prop where
  unique : ∃! v, Replies a test n x y w v
  detailed : ∀ v, Replies a test n x y w v →
    v = (invocations w).map (method a test n x y) ∧
    w.length = (primitives w).length + v.length ∧
    (∀ e ∈ v, 0 < e.2.cost) ∧
    bill a test n x y w = (primitives w).length + (v.map (fun e => e.2.cost)).sum

theorem processed {w : List (Op n x y K)} (h : Authentic a test n x y w) :
    Processed a test n x y w := by
  refine ⟨⟨_,(replies h _).mpr rfl,fun b => (replies h b).mp⟩,?_⟩
  intro v e
  obtain rfl := (replies h v).mp e
  obtain ⟨count,cost⟩ := charges a test n x y w
  refine ⟨rfl,by rw [List.length_map,count],?_,?_⟩
  · intro t ht
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
    exact method_pos a test n x y k
  · rw [List.map_map]
    exact cost

end
end FastLDMI.Gate
