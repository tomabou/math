import FastLDMI.TS2.Atlas.Step

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Branch

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D U F : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {p : Place a n m} {z y z₀ : State a K}

variable {Z : Sparse.Patch (Fin n) K r} {t : Fin r → Fin n} {π : Fin n → Fin r}
    {w : Fin n → ℕ} {o : Local.Desk K} {E : ℕ}

variable {u : Atlas.Linked mode P C D d γ e x h φ L p z}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

def applyChange (o : Local.Desk K) (p : Place a n m) (z : State a K) :
    Local.Change (Fin n) K n → Pulse (Write.Package a K)
  | .vacant => do let _ ← ref false; Pulse.join z []
  | .some F π Z => do
    let _ ← ref true
    let _ ← ref F
    let _ ← ref F.l
    let t ← ref F.core
    let q ← ref π
    let g ← ref p.hub
    let A ← ref Z
    let i ← ref p.root
    Cross.execute o z p.mark t q g A i

def Good (mode : Bool) (P : Input V K) (C : V → Prop) (d : Fin a → V)
    (γ : V → Fin a) (h : V) (q : V → ℤ) (M : Matrix V V K)
    (z : State a K) (m : ℕ) (y : Write.Package a K) :=
  Kept d C z y.1 ∧ Solved mode P C h q M (snap d γ y.1) ∧
  y.1.grade = z.grade + Clock.delta y.2 ∧ y.2.length ≤ 8*(m+2)

variable {F : Chip.Layout (Fin n) K n}

theorem apply_some {π : Fin n → Fin F.l} {Z : Sparse.Patch (Fin n) K F.l}
    (a₀ : o.Valid mode a E) (u : Atlas.Linked mode P C D d γ e x h φ L p z)
    (v : Atlas.Grid D d γ) (b : Arbor.Branch P C h q M l φ x L) (c : Alt P.mat) (n₀ : Honest P)
    (w₀ : Local.allowed mode (p.slots (snap d γ z) e) w)
    (y : Local.Alter (p.slots (snap d γ z) e) p.heavy p.root w
      ((snap d γ z).contact x e) ((snap d γ z).probe x e p.root φ) F π Z) :
    (applyChange o p z (.some F π Z)).Ensures (Good mode P C d γ h q M z m)
      (3000*E*(m+2)) := by
  have r := Cross.execute_ok a₀ (u.sound y.ready y.inverse)
  have k : F.m = m := by
    rw [←u.size,←y.side.2,card_image_of_injective _ y.side.1,card_univ,Fintype.card_fin]
  have t : F.l ≤ 2*m+2 := by simpa only [k] using y.span
  have j := Nat.mul_le_mul_left E t
  have h' : 2+(2+(2+(2+(2+(2+(2+(2+1100*E*(F.l+1)))))))) ≤ 3000*E*(m+2) := by
    linarith only [j,a₀.space,Nat.zero_le (E*m),Nat.zero_le a]
  rw [applyChange]
  apply Pulse.Ensures.mono _ h'
  iterate 8 apply Pulse.local_read
  apply Pulse.Ensures.post r
  rintro x ⟨j,w,g⟩
  exact ⟨kept u.inner u.loc.table j.toFixed,u.step v j b c n₀ y.ready w₀,w,by omega⟩

end Branch

end
end FastLDMI.TS2
