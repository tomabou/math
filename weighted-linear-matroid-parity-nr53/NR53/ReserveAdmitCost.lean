import NR53.ReserveAdmit
import NR53.PaidWhile

/-! Registration uses a real branch. Old indices do not execute the full fan loop. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front

section
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {C : I → Config F} {S S' : I → Station F} {L : I → ℕ} {c₁ : X → Config F}

theorem paid_admit (c : Fixed F c₁) (q : Fixed F q₁) (i : Fixed F i₁)
    (t₀ : Budget T) (e : ∀ j, (amount (c₁ (x j)) (i₁ (x j)):ℝ) ≤ T j) :
    Paid F x (fun j => allowEntry (c₁ (x j)) (q₁ (x j)) (i₁ (x j))) T := by
  apply Paid.split t₀ ((fixed_oldAt c.fst i).paid x t₀)
  · exact (q.paid (fun j : {j // oldAt (c₁ (x j)).1 (i₁ (x j)) = true} => x j)
      (T:=fun j => T j.val) (fun j => t₀ j.val)).congr fun j =>
      (ite_eq_left j.property).symm
  · have v := paid_fan (x:=fun j : {j // oldAt (c₁ (x j)).1 (i₁ (x j)) ≠ true} => x j)
      c.snd.fst c.snd.snd.fst i q (T:=fun j => T j.val)
      (fun j => t₀ j.val) (fun j => by simpa only [amount,ite_eq_right j.property] using e j.val)
    exact v.congr fun j => (ite_eq_right j.property).symm

theorem receipt_pos (c : Config F) (s : Station F) (i t : ℕ) : 1 ≤ receipt c s i t :=
  Nat.le_add_left_of_le (Nat.mul_pos (by omega) (Nat.succ_pos _))

end

/-! Sum the degrees of the original numbers already confirmed. At a new confirmation this sum increases by at least the whole scanned list length. -/
section
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}
variable {v w v₀ v₁ : Desk F H (Fin n)} {A B : Set (Fin n)} {P : Fin n → Prop}
variable {z₀ z₁ : Office F}
variable {q' : Index} {W W' : Finset (Fin n)} {c₀ : Config F} {s₁ s₂ : Station F}

def issued (L : Posted F (Fin n)) := univ.filter L.used

def volume (q : Index) (W : Finset (Fin n)) := ∑ i ∈ W, degree q (i.val+1)
def orderedCost (c : Config F) (L : Posted F (Fin n)) :=
  ∑ i ∈ issued L, amount c i.val

theorem issued_mem : a ∈ issued L ↔ L.used a := by simp [issued]
theorem issued_more {G : Posted F (Fin n)}
    (v : ∀ j, G.used j ↔ j = a ∨ L.used j) :
    issued G = insert a (issued L) := by ext; simp [issued_mem,v]

theorem volume_more (h : More q q' t) (a₀ : a ∉ W) :
    volume q W + degree q' (a.val+1) ≤ volume q' (insert a W) := by
  rw [volume,volume,sum_insert a₀,Nat.add_comm]
  exact Nat.add_le_add_left (sum_le_sum fun _ _ => h.bigger _) _

theorem volume_le (h : More base q t) (W : Finset (Fin n)) :
    volume q W ≤ t := by
  let v : Fin n → ℕ := fun i => i.val+1
  have e : Set.InjOn v W := fun i _ j _ g => Fin.ext (Nat.succ.inj g)
  have l := h.total (W.image v)
  rw [sum_image e] at l
  simpa [volume,v,degree,base,blank] using l

theorem cost_insert {G : Posted F (Fin n)} (a₀ : ¬L.used a)
    (v : ∀ j, G.used j ↔ j = a ∨ L.used j) :
    orderedCost c₀ G = orderedCost c₀ L + amount c₀ a.val := by
  rw [orderedCost,issued_more v,sum_insert (mt issued_mem.mp a₀),Nat.add_comm]
  rfl

end

end NR53.Reserve
