import NR15.Root.VaultReady

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Vault
open NR53 NR15.Run Finset NR15.Root.Port
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.RangeCheck NR53.Skew Matrix Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {M K B : Matrix I I F} {S T U Q R X W : Finset I}
    {e : I → ℕ} {χ : I → Bool} {i j k : I} {o : ℕ} {D D₀ D₁ : Factors F}
    {n m q r a b : ℕ} {A L C : Grid F} {s t : Stack} {ids js : Mem ℕ}
    {δ η ε : ℝ}
open DNS.Spine Fieldwork
variable {h : I → I} {f g : Mem ℕ} {c : Mem Bool} {v : Seed F} {j₀ : ℕ}

abbrev Local (F : Type) := (Factors F × Stack) × Mem Bool × Mem ℕ

theorem quick_pick : Quick F (fun x : Local F => x.1.2.1)
    (fun x => Spine.picked x.1.2 x.2.1) :=
  Stack.paid_take _ (by circuit)
    (show Fixed F (fun x : Local F × ℕ => x.1.2.1 x.2) by circuit)
    (Quick.unit _) (fun _ => le_add_of_nonneg_right zero_le_one)

abbrev Form (F : Type) := (Local F × Stack) × Grid F

theorem quick_rows : Quick F (fun x : Form F => (x.1.2.1+1)*(x.1.1.1.2.1+1))
    (fun x => ((rowsFor x.2 x.1.2 x.1.1.1.2 x.1.1.2.2,x.1.1.2.1),x.1.1.2.2,x.1.1.1.2)) := by
  apply Quick.pair
  · exact Quick.pair (quick_unfold (by circuit) (by circuit) (by circuit) (fun _ => le_rfl))
      (Quick.fixed _ (by circuit))
  exact Quick.fixed _ (by circuit)

def prepare (F : Type) [Field F] [DecidableEq F] (u : 0 < ε) : Job F (Local F) (Seed F) :=
  ((Job.fast _ _ quick_pick).along id (by circuit)).seq <|
    ((ask F u).along (fun x => (x.1.1.1,pad x.2,pad x.1.1.2)) (by circuit)).seq
      (Job.fast _ _ quick_rows)

theorem ask_runs (u : 0 < ε) (v : s.1 ≤ t.1)
    (z : sampling ε (s.1+1) (width D) (t.1+1) + 1 ≤ n) :
    (ask F u).Runs (D,pad s,pad t) (sample D (pad s) (pad t)) n ∧
      (s.1+1)*(t.1+1)+1 ≤ n ∧ t.1+1 ≤ n := by
  have e := (sampling_box (q:=width D) u (Nat.succ_pos s.1) (Nat.succ_le_succ v)).1
  have b : (s.1+1)*(t.1+1)+1 ≤ n := by
    exact_mod_cast (add_le_add_left e 1).trans z
  have w : t.1+1 ≤ n := by rw [Nat.add_mul,Nat.one_mul] at b; omega
  exact ⟨⟨_,⟨Nat.succ_pos _,Nat.succ_le_succ v,le_rfl,rfl⟩,
    le_trans (le_add_of_nonneg_right zero_le_one) z,by omega⟩,b,w⟩

theorem prepare_runs (u : 0 < ε) (a : Pointed e T t) (y : Paint e χ T c)
    (z : sampling ε ((dark χ T).card+1) (width D) (T.card+1) + 1 ≤ n) :
    (prepare F u).Runs ((D,t),c,f) (seed D t c f) n := by
  let s := Spine.picked t c
  have p : s.1 = (dark χ T).card := (a.picked y).size
  have w : s.1 ≤ t.1 := by rw [p,a.size]; exact card_le_card (filter_subset ..)
  rw [← p,← a.size] at z
  obtain ⟨k,r,l⟩ := ask_runs u w z
  exact ⟨(((D,t),c,f),s),⟨rfl,rfl,l⟩,((((D,t),c,f),s),sample D (pad s) (pad t)),
    ⟨rfl,k⟩,⟨rfl,r⟩⟩

theorem release_runs (u : 0 < ε) (v : s.1 ≤ t.1)
    (z : sampling ε (s.1+1) (width D) (t.1+1) + 1 ≤ n) :
    (expand F).Runs ((s,t),sample D (pad s) (pad t)) (release D s t) n :=
  ⟨rfl,(ask_runs u v z).2.1⟩

end NR15.Root.Vault
