import FastLDMI.Shade.Budget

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
open Unroll
variable {s v w : List (Stamp V K)} {c : Stamp V K} {r r' : List (Event V K)}
  {X Y Z₁ : Stripe V K} {o : Event V K} {φ : Finset V → Bool}
open Armed
variable {G : Charge V K}

def field (X : Stripe V K) : Store V K := ⟨⟨X.m,X.q,0⟩,X.nodes⟩

theorem all_sane (w : Valid P J X L) : Sane univ X.m :=
  ⟨fun i _ => mem_sons.mpr ⟨mem_univ _,w.fixed i⟩⟩

theorem off_root (v : Opens P J X L h l f b M a) (d : i ≠ h) (G : Charge V K) :
    total G (part univ X.m i) (field (opening X h b a)) =
      total G (part univ X.m i) (field X) := by
  apply congr_total
  · intro j r
    exact if_neg (fun e => d ((mem_part.mp r).2.symm.trans e))
  intro j r
  exact if_neg (fun e => d ((mem_part.mp (mem_sons.mp r).1).2.symm.trans e))

theorem on_root (v : Opens P J X L h l f b M a) (G : Charge V K) :
    total G (part univ X.m h) (field (opening X h b a)) =
      ∑ i ∈ sons (part univ X.m h) b.m, tally G (part (part univ X.m h) b.m i) i (a i) := by
  change _ = total G (part univ X.m h) ⟨b,a⟩
  exact congr_total G (fun _ u => if_pos (mem_part.mp u).2)
    (fun _ u => if_pos (mem_part.mp (mem_sons.mp u).1).2)

theorem on_fork (v : Opens P J X L h l f b M a) (G : Charge V K) :
    total G univ (field X) =
      G (part univ X.m h) h f + total G univ (field (opening X h b a)) := by
  have g := all_sane v.valid
  have z : ∀ i ∈ univ, ∀ j ∈ univ,
      (field (opening X h b a)).m i = (field (opening X h b a)).m j → X.m i = X.m j :=
    fun _ _ _ _ e => v.finer e
  rw [regroup G g z]
  have r : h ∈ sons univ X.m := mem_sons.mpr ⟨mem_univ _,v.fixed⟩
  change (∑ i ∈ sons univ X.m, tally G (part univ X.m i) i (X.nodes i)) = _
  rw [← add_sum_erase _ _ r,← add_sum_erase _ (fun i => total G (part univ X.m i)
    (field (opening X h b a))) r,on_root v,v.tag,tally,add_assoc]
  congr 1
  congr 1
  apply sum_congr rfl
  intro i b'
  obtain ⟨d,u⟩ := mem_erase.mp b'
  rw [off_root v d]
  exact (Armed.single (x:=field X) G (childAt u) (fun j k => (mem_part.mp k).2)).symm

theorem leaves (w : Bottom X) (G : Charge V K) : total G univ (field X) = 0 := by
  apply sum_eq_zero
  intro j k
  have r : X.m j = j := (mem_sons.mp k).2
  change tally G _ _ (X.nodes j) = 0
  cases d : X.nodes j with
  | pair | point => rfl
  | fork => exact (w j _ _ _ _ (by rwa [r])).elim


end
end FastLDMI.Shade
