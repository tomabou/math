import NR53.ReserveCalls

/-! Share the corrected contact list between the union accounting and the work-list update. The list is computed before either use. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}

theorem paid_pair_of_charge (z : Paid F x Z T) (u : Paid F x K T)
    (d : Paid F x D T) (e : Paid F x D' T) (y : Paid F x Y T)
    (b : Charge K D T) :
    Paid F x (fun i => ((appendLog (Z i).1 (Y i),
      settle (Z i).1.1.1 (Z i).2 (K i) (Y i) (D i)),notes (Z i) (K i) (D i) (D' i))) T := by
  apply (z.pair (u.pair (d.pair (e.pair y)))).seq
  have h := Paid.input (F:=F) (T:=T) (a:=fun i => (Z i,K i,D i,D' i,Y i))
  have c := h.snd.snd.fst
  have p := h.snd.snd.snd.snd
  have a := (h.fst.fst.pair p).thenFixed (fixed_appendLog Fixed.left Fixed.right) b.time
  exact (a.pair (b.settle_cost h.fst.fst.fst.fst h.fst.snd h.snd.fst c p)).pair
    (paid_notes h.fst h.snd.fst c h.snd.snd.snd.fst b)

theorem paid_report (z : Paid F x Z T) (q : Paid F x Q T)
    (u : Paid F x K T) (a : Paid F x N T) (d : Paid F x D T)
    (h : ∀ i, 1 ≤ K i)
    (e : ∀ i, (actionFee (Q i) (K i) (N i):ℝ) ≤ T i) :
    Paid F x (fun i => (commit (Z i) (Q i) (K i) (N i),
      reports (Z i) (Q i) (K i) (N i) (D i))) T := by
  have l (i) : K i ≤ actionFee (Q i) (K i) (N i) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have t₀ : Budget T := fun i => le_trans (by exact_mod_cast (h i).trans (l i)) (e i)
  have y := paid_corrected z u a t₀ (fun i => (Nat.cast_le.mpr (l i)).trans (e i))
  have v := paid_neighbors z q y a t₀ (fun i => le_trans (Nat.cast_le.mpr
    (le_trans (show degree (Q i) (N i+1) ≤ _ + 2 from Nat.le_add_right _ _)
      (Nat.le_mul_of_pos_right _ (h i)))) (e i))
  apply paid_pair_of_charge z u v d y
  refine ⟨h,fun i => le_trans ?_ (e i)⟩
  unfold actionFee
  norm_cast
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ neighbor_length)

/-! One cached raw sweep, one ascent with messages and one final publication. Its time is bounded by the same fee as the version without notifications. -/
theorem paid_broadcast {W : I → Office F} {L : I → ℕ}
    (e : ∀ i, Broadcast (Q i) (K i) (N i) (Z i) (W i) (L i) (D i) (D' i))
    (z : Paid F x Z T) (q : Paid F x Q T)
    (u : Paid F x K T) (a : Paid F x N T) (v : Paid F x D T) (h : ∀ i, 1 ≤ K i)
    (b : ∀ i, (feeAt (Q i) (K i) (N i) (L i):ℝ) ≤ T i) :
    Paid F x (fun i => (W i,D' i)) T := by
  have l (i) : ((L i:ℝ)+1)*((K i:ℝ)+1) ≤ T i := by
    apply le_trans _ (b i)
    unfold feeAt;push_cast
    gcongr <;> linarith [Nat.cast_nonneg (α:=ℝ) (degree (Q i) (N i+1))]
  have g : Budget T := fun i => le_trans
    (one_le_mul_of_one_le_of_one_le (by simp) (by simp)) (l i)
  have d (i) : (degree (Q i) (N i+1):ℝ) ≤ T i := by
    apply le_trans _ (b i)
    unfold feeAt;norm_cast
    exact (show degree (Q i) (N i+1) ≤ degree (Q i) (N i+1)+L i+2 by omega).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have c := z.thenFixed ((Fixed.num 3).times Fixed.var.fst.fst.fst.fst.fst) g
  choose w y m s l' using fun i => (e i).2
  have r := paid_calls m (fun i => (e i).1) l c v (paid_launch z q u a g d)
  have f (i) : (actionFee (Q i) (K i) (N i):ℝ) ≤ T i := by
    apply le_trans _ (b i)
    unfold actionFee feeAt
    gcongr <;> omega
  apply (r.pair (q.pair (u.pair a))).seq
  have g₀ := Paid.input (F:=F) (T:=T)
    (a:=fun i => ((w i,y i),Q i,K i,N i))
  exact (paid_report g₀.fst.fst g₀.snd.fst g₀.snd.snd.fst g₀.snd.snd.snd
    g₀.fst.snd h f).congr fun i => Prod.ext (s i).symm (l' i).symm

end NR53.Reserve
