import NR53.HIEntry
import UMP.HIReverseInput

/-! Original names remain distinct even for equal columns. Reserve
names are disjoint from both input columns and unit columns. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.Dictionary UMP.HI.Reverse
variable {r p N j k : ℕ} {J : Selection p} {S : Selection r}

def ident : Vertex p r N → ℕ
  | .inl (i,b) => 2*i.val+leg b
  | .inr (.inl i) => 2*p+i.val
  | .inr (.inr (i,b)) => 2*p+r+2*i.val+leg b

theorem size_id (x : Vertex p r N) : ident x < 2*p+r+2*N := by
  rcases x with ⟨i,b⟩|i|⟨i,b⟩
  · cases b <;> simp [ident,leg] <;> omega
  · simp only [ident]; omega
  · cases b <;> simp [ident,leg]; omega

theorem ident_inj : Function.Injective (ident (p := p) (r := r) (N := N)) := by
  rintro (⟨i,b⟩|i|⟨i,b⟩) (⟨l,d⟩|l|⟨l,d⟩) e
  all_goals
    try cases b
    all_goals try cases d
  all_goals (simp [ident,leg,Fin.ext_iff] at e ⊢; omega)

def atBase (p r : ℕ) (v : Mem Bool) (i : ℕ) : Bool :=
  if i < 2*p then v (i/2) else if i < 2*p+r then true else decide ((i-(2*p+r))%2 = 1)

def partner (p r i : ℕ) :=
  let start := if i < 2*p then 0 else 2*p+r
  if i < 2*p ∨ 2*p+r ≤ i then
    if (i-start)%2 = 0 then i+1 else i-1
  else i

theorem atBase_eq {v : Mem Bool} (h : ∀ i : Fin p, (v i.val = true ↔ i ∈ J))
    (x : Vertex p r (N+1)) :
    atBase p r v (ident x) = (UMP.HI.Reverse.setup J S N).base x := by
  rcases x with ⟨i,b⟩|i|⟨i,b⟩
  · have t : 2*i.val+leg b < 2*p ∧ (2*i.val+leg b)/2 = i.val := by
      cases b <;> simp [leg]; omega
    apply Bool.eq_iff_iff.mpr
    simp [atBase,ident,t.1,t.2,UMP.HI.Reverse.setup,h]
  · simp [atBase,ident,UMP.HI.Reverse.setup,i.isLt]
  · have t : ¬2*p+r+2*i.val+leg b < 2*p := by omega
    have w : ¬2*p+r+2*i.val+leg b < 2*p+r := by omega
    simp only [atBase,ident,t,w,↓reduceIte,UMP.HI.Reverse.setup]
    cases b <;> simp [leg]; omega

theorem partner_eq (x : Vertex p r (N+1)) :
    partner p r (ident x) = ident ((UMP.HI.Reverse.setup J S N).mate x) := by
  rcases x with ⟨i,b⟩|i|⟨i,b⟩
  · cases b <;> simp [partner,ident,leg,UMP.HI.Reverse.setup]; split_ifs <;> omega
  · simp [partner,ident,UMP.HI.Reverse.setup,i.isLt]
  · cases b <;> simp [partner,ident,leg,UMP.HI.Reverse.setup] <;> split_ifs <;> omega

end NR53.Ordinary.HI
