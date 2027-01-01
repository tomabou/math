import FastLDMI.Arms.Dag.Prepare

/-! # Publishing a list of linear tests with shared recovery stacks -/
open Finset
namespace FastLDMI.Arms.Dag

inductive Mark (I K : Type)
  | add (i : I)
  | climb (s : Finset I) (x : Symbol I K)

structure Card (I K : Type) where
  f : Term I K
  stack : List (Mark I K)

abbrev Label (I K : Type) := (I × I) × Card I K

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Symbol I K} {ρ : I → K} {P Q : Script I K}
    {T : List (I × I)} {S : List (Script I K)}
    {tag : I × I} {marks : List (Mark I K)}

def Script.deck : Script I K → List (Mark I K) → (I × I) → List (Label I K)
  | empty,_,_ => []
  | say e,u,r => [(r,⟨e,u⟩)]
  | fork p q,u,r => p.deck u r ++ q.deck u r
  | add i p,u,r => p.deck (.add i :: u) r
  | lift s x p,u,r => p.deck (.climb s x :: u) r

def publish : List (I × I) → List (Script I K) → List (Label I K)
  | r :: t, p :: s => p.deck [] r ++ publish t s
  | _,_ => []

def QuietList (ρ : I → K) (l : List (Label I K)) := ∀ v ∈ l, v.2.f.val ρ = 0

def Work (l : List (Label I K)) := (l.map (fun u => u.2.f.size+1)).sum

section
omit [Fintype I] [LinearOrder I]

@[simp] theorem quiet_append {s t : List (Label I K)} :
    QuietList ρ (s ++ t) ↔ QuietList ρ s ∧ QuietList ρ t := by
  simp only [QuietList,List.forall_mem_append]

@[simp] theorem Script.quiet : QuietList ρ (P.deck marks tag) ↔ P.Silent ρ := by
  induction P generalizing marks with
  | empty => simp [deck,QuietList,Silent]
  | say => simp [deck,QuietList,Silent]
  | fork _ _ a b => rw [deck,quiet_append,a,b];rfl
  | add _ _ h => rw [deck,h];rfl
  | lift _ _ _ h => rw [deck,h];rfl

omit [Field K] in
@[simp] theorem Script.length_deck : (P.deck marks tag).length = P.count := by
  induction P generalizing marks <;> simp_all [deck,count]

omit [Field K] in
theorem Script.work (p : Script I K) (m : List (Mark I K)) (a : I × I) :
    Work (p.deck m a) ≤ p.size := by
  induction p generalizing m <;> simp only [deck,Work,List.map_append,List.sum_append,
    List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,size] at *
  · omega
  · omega
  · next x y ih g => specialize ih m;specialize g m;omega
  · next i _ ih => specialize ih (.add i :: m);omega
  next s x _ ih => specialize ih (.climb s x :: m);omega

omit [Field K] in
theorem Script.stackSize (p : Script I K) (m : List (Mark I K))
    (a : I × I) (v : Label I K) (h : v ∈ p.deck m a) :
    v.1 = a ∧ v.2.stack.length ≤ m.length + p.size := by
  induction p generalizing m with
  | empty => simp [deck] at h
  | say => simp [deck] at h;subst v; simp
  | fork _ _ ih g =>
    rw [deck,List.mem_append] at h
    rw [size]
    rcases h with e|e
    · obtain ⟨k,l⟩ := ih _ e;exact ⟨k,by omega⟩
    obtain ⟨k,l⟩ := g _ e;exact ⟨k,by omega⟩
  | add _ _ ih | lift _ _ _ ih =>
    rw [deck] at h
    obtain ⟨k,l⟩ := ih _ h
    rw [List.length_cons] at l
    rw [size]; exact ⟨k,by omega⟩

end

theorem Running.publish {L : Finset I} (v : Running M 0 L T S) :
    (Dag.publish T S).length = entries S ∧ Work (Dag.publish T S) ≤ nodes S ∧
      ∀ x ∈ Dag.publish T S, x.2.stack.length ≤ nodes S := by
  induction T generalizing S with
  | nil => cases S <;> simp_all [Running,Dag.publish,Work,nodes,entries]
  | cons a T ih =>
    cases S with
    | nil => exact v.elim
    | cons p s =>
      obtain ⟨l,q,g⟩ := ih (v.2 p.silent_zero).2
      rw [Dag.publish]
      constructor
      · simp [entries] at l ⊢
        exact l
      refine ⟨?_,?_⟩
      · have y := p.work [] a
        simp only [Work,nodes,List.map_append,List.sum_append,List.map_cons,
          List.sum_cons] at q y ⊢
        omega
      intro x m
      simp only [nodes,List.map_cons,List.sum_cons]
      rcases List.mem_append.mp m with e|e
      · have h := (p.stackSize [] a _ e).2; simp only [List.length_nil] at h;omega
      exact (g _ e).trans (Nat.le_add_left _ _)

end FastLDMI.Arms.Dag
