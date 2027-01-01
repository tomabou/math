import FastLDMI.Tier.Target.Used

/-! # One finite request set per owner -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Target
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice RestorePrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : RestorePrice.Jobs V K} {ρ : RestorePrice.Move V}



variable {η : Words V} {D₀ D₁ D₂ : List (V × V)} {σ₀ : Slots V}

variable {Φ : V → Finset V}


open Pulse

def Exact (ξ : Base V K) (α : RestorePrice.Jobs V K) (Φ : V → Finset V) :=
  ∀ h j, j ∈ Φ h ↔ Required ξ α h j

def need (v : Axis V) (σ : V → V) (η : Words V) (S : V → V → Bool) (h j : V) := do
  let r ← Pulse.read σ j
  let a ← equal v r j
  test a (fun _ => ref false) (fun _ => do
    let rows ← ref η.row
    let g ← Pulse.read rows h
    let i ← Pulse.read g j
    let t ← Pulse.read S i
    Pulse.read t h)

theorem need_val (v : Axis V) (σ : V → V) (η : Words V) (S : V → V → Bool) (h j : V) :
    (need v σ η S h j).val ↔ σ j ≠ j ∧ S (η.row h j) h := by
  simp only [need,bind_val,Pulse.read,equal,test_val,decide_eq_true_eq,ref_val]
  split <;> simp_all

theorem need_time (v : Axis V) (σ : V → V) (η : Words V) (S : V → V → Bool) (h j : V) :
    (need v σ η S h j).time ≤ 28 := by
  simp only [need,bind_time,Pulse.read,equal,test_time,ref_time]
  split <;> decide

variable [DecidableEq K]

def index (v : Axis V) (σ g : V → V) (η : Words V) (X : Matrix V V K) := do
  let S ← tab v (used v σ g X)
  tab v fun h => Pulse.mask v (need v σ η S h)

theorem index_exact (v : Axis V) (f : Frame ξ α η) :
    Exact ξ α (index v ξ.mate α.key η ξ.reads).val := by
  intro h j
  simp only [index,bind_val,tab_val,mask_val,Axis.mem_bits,need_val,used_val]
  refine ⟨?_,?_⟩
  · rintro ⟨d,i,w,t,e⟩
    subst h
    exact ⟨d,i,rfl,w,by rw [←f.rows i j w d]; exact t⟩
  rintro ⟨d,i,e,w,t⟩
  subst h
  exact ⟨d,i,w,by rw [f.rows i j w d]; exact t,rfl⟩

theorem index_time (v : Axis V) (σ g : V → V) (η : Words V) (X : Matrix V V K)
    (h : v.len ≤ n) : (index v σ g η X).time ≤ 100*(n+1)^2 := by
  let S := tab v (used v σ g X)
  have a := tab_le v (used_time v σ g X)
  have b := tab_le v (fun i => mask_le v (need_time v σ η S.val i))
  unfold S at b
  simp only [index,bind_time]
  linarith [Nat.mul_le_mul h h,Nat.zero_le (n*n)]
end
end FastLDMI.Tier.Target
