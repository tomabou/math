import FastLDMI.DTree.Answer
import FastLDMI.Tier.Service.Query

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

/-! # One metered decision on the terminal and duplicate matrix -/

abbrev Ends (T : Type) := Option (T × T)

def chosen : Ends T → Finset T
  | none => ∅
  | some (i,j) => {i,j}

def parse : Option (Match.Win T V) → Ends T
  | some ⟨_,[i,j],_⟩ => some (i,j)
  | _ => none

def admissible (s : Seat A c U p w P u₀.toBed M) : Ends T → Prop
  | none => True
  | some (i,j) => i ≠ j ∧ {i,j} ⊆ U ∧ ∃ d, Reg s.layout.table (axes {i,j} d)

def Strict (s : Seat A c U p w P u₀.toBed M) (x : Ends T) :=
  admissible s x ∧ (x.isSome = true ↔ Success s)

theorem parse_ok (s : Seat A c U p w P u₀.toBed M)
    {x : Option (Match.Win T (Axes T I))}
    (y : Match.Correct s.layout.table U univ x) : Strict s (parse x) := by
  cases x with
  | none =>
    refine ⟨trivial,⟨by simp [parse],?_⟩⟩
    rintro ⟨t,a,h,d,q⟩
    exact (y t d ⟨a,subset_univ _,h,q⟩).elim
  | some e =>
    obtain ⟨⟨a,_,h,q⟩,_,u,_⟩ := y
    rw [List.toFinset_card_of_nodup u] at h
    rcases e with ⟨n,l,d⟩
    change l.length = 2 at h
    rcases l with _|⟨i,_|⟨j,_|⟨k,l⟩⟩⟩ <;> simp at h
    simp only [List.nodup_cons,List.mem_singleton] at u
    change Strict _ (some (i,j))
    have v : {i,j} ⊆ U := by simpa using a
    have r : Reg s.layout.table (axes {i,j} d.toFinset) := by simpa using q
    exact ⟨⟨u.1,v,_,r⟩,fun _ => ⟨_,v,by simp [u.1],_,r⟩,fun _ => rfl⟩

def access (u : Store (Axes T I) K) : Match.Access T (Axes T I) K := fun i j =>
  let x := Port.route inl u.m i
  let y := Port.route inl u.m j
  let c := Tag.gated id u.q u.B (some x) (some y)
  ⟨c.value,c.cost+steps [.read,.jump,.read,.jump,.read,.read,.read,.write,
    .read,.jump,.read,.jump,.read,.read,.read,.write,.read,.read,.read,.read,.jump,.write]⟩

theorem served (s : Seat A c U p w P u₀.toBed M) :
    Match.Serves (access u₀) s.layout.table ∧ Alt s.layout.table := by
  have t := tight_alt (s.sheet.alt (Span.all _)) u₀.q
  refine ⟨⟨?_,fun _ _ => by change 54 ≤ 100; decide⟩,⟨fun _ => t.diag _,fun _ _ => t.skew _ _⟩⟩
  intro i j
  change (if u₀.q (Port.route inl u₀.m i) + u₀.q (Port.route inl u₀.m j) = 0
    then u₀.B _ _ else 0) = tight u₀.q u₀.B _ _
  rw [tight_apply]; rfl

variable [DecidableEq K]

def detect (a : Axis T) (r : Axis (Axes T I)) (U : Finset T)
    (u : Store (Axes T I) K) : Result (Ends T) :=
  let l := Arms.Finish.members a U
  let y := Match.named l.value r.indices (access u)
  ⟨parse y.value,l.cost+y.cost+steps [
    .read,.read,.jump,.read,.read,.read,.jump,.read,.jump,.read,.read,.read,.jump,
    .read,.read,.jump,.read,.read,.jump,.read,.read,.write,.write,.write]⟩

omit [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] in
theorem len_le (a : Axis T) (r : Axis (Axes T I)) [Fintype T] [Fintype I] : a.len ≤ r.len := by
  rw [a.length_eq,r.length_eq]
  exact Fintype.card_le_of_injective _ inl_injective

private theorem time {x y l n : ℕ} (a : x ≤ 6+11*n) (b : y ≤ 701000000*(l+n+1)^2)
    (h : l ≤ n) : x+y+24 ≤ 3000000000*(n+1)^2 := by
  nlinarith [Nat.pow_le_pow_left (show l+n+1 ≤ 2*(n+1) by omega) 2]

theorem detect_ok (a : Axis T) (r : Axis (Axes T I)) (s : Seat A c U p w P u₀.toBed M) :
    Strict s (detect a r U u₀).value ∧ (detect a r U u₀).cost ≤ 3000000000*(r.len+1)^2 := by
  obtain ⟨t,n,y⟩ := Arms.Finish.members_spec a U
  obtain ⟨x,d⟩ := served s
  obtain ⟨f,l⟩ := Match.named_ok n r.nodup x d
  rw [t,show r.indices.toFinset = univ from (Index.ofAxis r).complete] at f
  have k := len_le a r
  refine ⟨parse_ok s f,time (y.trans (by omega)) l ?_⟩
  rw [← List.toFinset_card_of_nodup n,t]
  exact (card_le_univ _).trans (a.length_eq ▸ k)

def probe (T I K : Type) [Field K] [DecidableEq K] [DecidableEq T] [DecidableEq I] :
    Service.Probe T I K := fun a _ r U u =>
  let x := detect a r U u
  Pulse.invoke ⟨x.value.isSome,x.cost + steps [.read,.read,.read,.read,.jump,.read,.jump,.write]⟩

theorem probe_ok (a : Axis T) (b : Axis I) (r : Axis (Axes T I)) :
    Answers (probe T I K) a b r (3000000001*(r.len+1)^2+10) := by
  intro A c U p w P u₀ M s
  obtain ⟨v,y⟩ := detect_ok a r s
  exact ⟨v.2,show 1+((detect a r U u₀).cost+8) ≤ _ by omega⟩

end Root

end
end FastLDMI.DTree
