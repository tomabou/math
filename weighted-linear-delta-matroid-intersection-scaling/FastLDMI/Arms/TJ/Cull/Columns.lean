import FastLDMI.Arms.TJ.Cull.Stamp

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

variable {tag : I × I} {z : Option I} {r₀ : Trail.Flags K}
namespace Pay

def rewind {α : Type} : List α → List α → Measured (List α)
  | [],r => ⟨r,steps [.read,.jump,.read]⟩
  | i::l,r =>
    let y := rewind l (i::r)
    ⟨y.result,y.time + steps [.read,.jump,.read,.read,.read,.write,.write,.jump]⟩

theorem rewind_spec {α : Type} (s t : List α) :
    (rewind s t).result = s.reverse ++ t ∧ (rewind s t).time = 8*s.length+3 := by
  induction s generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons i s ih =>
    obtain ⟨h,e⟩ := ih (i::t)
    refine ⟨by simp [rewind,h],?_⟩
    change (rewind s (i::t)).time + 8 = _
    rw [e,List.length_cons];omega

def sift : List (Label I K) → List Bool → Measured (List (Label I K))
  | x::l,b::s =>
    let y := sift l s
    ⟨if b then x::y.result else y.result, y.time+
      steps [
        .read,.jump,.read,.jump,.read,.read,.read,.read,.jump,.read,
        .write,.write]⟩
  | _,_ => ⟨[],steps [.read,.jump,.read,.jump,.write]⟩

theorem sift_spec (l : List (Label I K)) (s : List Bool) :
    (sift l s).result = select l s ∧ (sift l s).time ≤ 12*s.length+5 := by
  induction l generalizing s with
  | nil => exact ⟨rfl,by change 5 ≤ _;omega⟩
  | cons x l ih =>
    cases s with
    | nil => exact ⟨rfl,le_rfl⟩
    | cons b s =>
      obtain ⟨h,e⟩ := ih s
      refine ⟨by cases b <;> simp [sift,select,h],?_⟩
      change (sift l s).time + 12 ≤ _
      rw [List.length_cons];omega

def collect (P : Script I K) (tag : I × I) (bs : List Bool) : Measured (List (Label I K)) :=
  let v := P.emit tag [] []
  let r := rewind bs []
  let q := sift v.result r.result
  ⟨q.result,v.time+r.time+q.time+steps [.read,.read,.jump,.read,.jump,.read,.read,.jump]⟩

theorem collect_spec (P : Script I K) (tag : I × I) (bs : List Bool) :
    (collect P tag bs.reverse).result = select (P.deck [] tag) bs ∧
    (collect P tag bs.reverse).time ≤ 14*P.size+20*bs.length+16 := by
  obtain ⟨j,b⟩ := P.emit_spec tag [] []
  obtain ⟨r,y⟩ := rewind_spec bs.reverse []
  obtain ⟨v,h⟩ := sift_spec (P.deck [] tag) bs
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at j r y
  rw [collect]
  dsimp only
  rw [j,r,v]
  refine ⟨rfl,?_⟩
  change _+8 ≤ _
  omega

end Pay

end Cull

end
end FastLDMI.Arms.TJ
