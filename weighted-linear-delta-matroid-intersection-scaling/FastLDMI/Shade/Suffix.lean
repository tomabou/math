import FastLDMI.Armed.Main

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}

def Close {α : Type} (u : ℤ) (s t : List α) :=
  ∃ i j : ℕ, (i:ℤ) ≤ u ∧ (j:ℤ) ≤ u ∧ s.drop i = t.drop j

namespace Close
variable {α : Type} {s v w : List α}

theorem self (s : List α) {u : ℤ} (p : 0 ≤ u) : Close u s s := ⟨0,0,p,p,rfl⟩

theorem pos (a : Close u s v) : 0 ≤ u := by obtain ⟨i,j,e,_⟩ := a; omega

theorem bigger (a : Close u s v) (b : u ≤ l) : Close l s v := by
  obtain ⟨i,j,k,t,z⟩ := a
  exact ⟨i,j,k.trans b,t.trans b,z⟩

theorem symm (a : Close u s v) : Close u v s := by
  obtain ⟨i,j,k,t,z⟩ := a
  exact ⟨j,i,t,k,z.symm⟩

theorem trans (a : Close u s v) (b : Close l v w) : Close (u+l) s w := by
  obtain ⟨i,j,k,t,z⟩ := a
  obtain ⟨r,q,g,e,d⟩ := b
  refine ⟨i + (r-j),q + (j-r),by omega,by omega,?_⟩
  rw [← List.drop_drop,← List.drop_drop,z,← d,List.drop_drop,List.drop_drop]
  congr 1; omega

theorem cons (g : α) (s : List α) : Close 1 (g :: s) s := ⟨1,0,le_rfl,by decide,rfl⟩

theorem equal (g : s = v) : Close 1 s v := g ▸ self s (by decide)

theorem edit (g h : α) (s : List α) : Close 1 (g :: s) (h :: s) := ⟨1,1,le_rfl,le_rfl,rfl⟩

theorem aligned {r : ℕ} (a : Close r s v) :
    ∃ j ≤ 2*r, s.drop r = v.drop j := by
  obtain ⟨i,j,k,t,z⟩ := a
  refine ⟨j + (r-i),by omega,?_⟩
  rw [← List.drop_drop,← z,List.drop_drop,Nat.add_sub_of_le (show i ≤ r by omega)]
end Close


end
end FastLDMI.Shade
