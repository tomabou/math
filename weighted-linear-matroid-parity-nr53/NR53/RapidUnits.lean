import NR53.RapidLink

/-! One potential simultaneously respects raw length and the logarithmic cost per maximal interval. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Rapid
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
variable {w : Layer F} {l q m : ℕ}

def units (n : ℕ) (z : Layer F) := min (mass n z) (funds n z * logFactor (Roll.depth z))

theorem Focus.limit_depth (f : Focus z) : limit z ≤ Roll.depth z := by
  rw [limit,ite_eq_left f.pending,Roll.depth,totalN]
  let j : Fin z.1.1.1 := ⟨_,f.valid⟩
  exact single_le_sum (f:=fun i : Fin z.1.1.1 => (z.2.2 i.val).2.1)
    (fun i _ => Nat.zero_le _) (mem_univ j)

theorem Good.balance (g : Good n z) (a : pending z = true) :
    ∃ l : ℕ, 0 < l ∧ effort z ≤ 7*l ∧
      units n (jump z (width z)) + units n (tail z) + l ≤ units n z := by
  obtain ⟨r,h,b⟩ := g.saves a
  have v := (g.opened a).2.2.2.1
  let k := logFactor (Roll.depth z)
  have u : effort z ≤ 7*k :=
    (Seek.height _ _).trans (Nat.mul_le_mul_left _ (logFactor_mono (g.focus a).limit_depth))
  refine ⟨min (width z) k,lt_min b (logFactor_pos _),?_,le_min ?_ ?_⟩
  · unfold k at *
    omega
  · exact (Nat.add_le_add (Nat.add_le_add (min_le_left _ _) (min_le_left _ _))
      (min_le_left _ _)).trans r.size
  have y (x : Layer F) (d : Roll.depth x < Roll.depth z) :
      units n x ≤ funds n x * k := (min_le_right _ _).trans
        (Nat.mul_le_mul_left _ (logFactor_mono d.le))
  refine (Nat.add_le_add (Nat.add_le_add (y _ r.smaller) (y _ v)) (min_le_right _ _)).trans ?_
  rw [← Nat.add_mul,← Nat.succ_mul]
  exact Nat.mul_le_mul_right k r.runs

theorem Good.cost (g : Good n z) (e : ℕ) (b : Replace.Packet F) :
    (walk e z b).1.1 ≤ b.1 + units n z ∧
    (walk e z b).2 ≤ (16*units n z + 5)*(n+1) := by
  induction e generalizing z b with
  | zero =>
    refine ⟨Nat.le_add_right _ _,?_⟩
    change 1 ≤ (16*units n z + 5)*(n+1)
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | succ e ih =>
    have r := g.size
    cases w : pending z
    · have t : effort z ≤ 3 := by simp only [effort,limit,w,ite_false,Bool.false_eq_true]; exact Seek.empty _
      rw [done w]
      refine ⟨Nat.le_add_right _ _,?_⟩
      dsimp only [charge]
      rw [r]
      have := Nat.mul_le_mul_right (n+1) t
      rw [Nat.add_mul]
      omega
    obtain ⟨l,d,s,u⟩ := g.balance w
    obtain ⟨y,_⟩ := g.saves w
    have k := ih y.inside b
    have m := ih (g.opened w).2.1 (push z (walk e (jump z (width z)) b).1)
    rw [step w]
    dsimp only [push,addLine,charge] at m ⊢
    rw [r]
    refine ⟨by omega,?_⟩
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add k.2 m.2)
      (Nat.mul_le_mul_right (n+1) s)) 4) ?_
    rw [← Nat.add_mul,← Nat.add_mul]
    have q := Nat.mul_le_mul_right (n+1)
      (show (16*units n (jump z (width z))+5)+(16*units n (tail z)+5)+7*l+4 ≤ 16*units n z+5 by omega)
    rw [Nat.add_mul] at q
    omega

end NR53.Phys.Reader.Collect.Rapid
