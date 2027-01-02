import NR15.Tier.ReStoreState
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Thaw.Fast
open Matrix Finset Module Skew Substitute Substitute.Pool Wedge.Recover
open NR53.Recovery NR53.Branched
open NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Recovery.Mid.Fir
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n k v : ℕ} {δ : ℝ} {J : Type*} {T : J → ℝ}
  {B : Base V n} {D : V → Act F n} {d : Desk F} {u : Supply F}
  {Γ : V → Upper (Fin n)} {O : V → FamilyOut F (Fin n)}
  {U : V → Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {root : Fin n → Fin n} {s : Fin n → Bool}
  {solver : Book.Solver F} {C : ℕ}

open NR53.Recovery.Mid NR53.Recovery.Mid.Fir.Fast NR15.Tier.Track
variable {O₀ : V → FamilyOut F (Fin n)}
  {Q : V → Tagged F (Fin n) (Fin n)} {Δ : Finset (Fin n)}
  {b : Wedge.Ext F (Fin n → F)} {S : Set V}
  {w : V → Fin u.1.2.1} {m t : V → ℕ}

variable {x : NR53.Recovery.Mid.Fir.Fast.Deck F} {h : Kit n u}


theorem budget_parts [NeZero n] {V : Type} [Fintype V]
    (z : Schedule n u k) (b : V → Fin u.1.2.1)
    (d : ∀ i j, i ≠ j → Disjoint (field n u (b i)) (field n u (b j)))
    {δ : ℝ} (e : 2 < δ) :
    ∑ i, balance δ (z.side (b i)) ≤
      linear δ ((shade n u).card + 2*k + 1) (n+n+(2*k+2*k)+1) := by
  let a := z.forest none
  have t := a.pieces (fun i => some (some (z.index (b i)))) (by
      rintro i x ex
      obtain rfl := (Option.some.inj ex).symm
      exact Bonds.below)
    (by
      rintro i j ne x y ex ey
      obtain rfl := (Option.some.inj ex).symm
      obtain rfl := (Option.some.inj ey).symm
      exact Bonds.apart z.lined (z.marked_apart (d i j ne)))
    (fun _ => Bonds.alive z.lined)
  have p := t.cap (fun i => allot_nn e a.M a.S a.Y i)
  have cap := (le_add_of_nonneg_left (allot_nn e a.M a.S a.Y a.x)).trans p
  have f := Mid.bound e a
  have g : a.m = (shade n u).card + 2*k+1 := z.size
  have o : a.N = n+n+(2*k+2*k)+1 := z.width none
  rw [g,o] at f
  exact le_trans cap f


def supplyTime (δ : ℝ) (n bands lit k : ℕ) :=
  (2*n:ℝ) * ((k:ℝ)+1) + Mid.linear (9/4+δ) (lit+2*bands+1) (n+n+(2*bands+2*bands)+1)

variable (r : Arrival n u d B D Γ U O k s H root) (pl : Placed h x)
include r pl

theorem volume :
    ∑ i, (((task x d).2.2 (pins D i).val).1.1.N + 1) ≤ 2*n := by
  classical
  let idx := fun x : Σ i, ↥(B.area i) => x.2.val
  have inj : Function.Injective idx := by
    rintro ⟨i,a,b⟩ ⟨j,x,z⟩ e
    change a = x at e
    subst x
    obtain rfl : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp (B.apart i j ne) b z
    rfl
  have c := Fintype.card_le_of_injective idx inj
  rw [Fintype.card_sigma,Fintype.card_fin] at c
  have z : ∀ i, ((task x d).2.2 (pins D i).val).1.1.N = Fintype.card (↥(B.area i)) := by
    intro i
    rw [access r pl i]
    exact (r.closed.stored.localData i).matrix.cells.count
  have h := Fintype.card_le_of_injective (pins D) r.closed.unique
  rw [Fintype.card_fin] at h
  simp_rw [z]
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  omega

theorem map_total : ∑ i, ((task x d).2.2 (pins D i).val).1.1.charge ≤
    (2*n:ℝ) * ((k:ℝ)+1) := by
  let a := fun i => (((task x d).2.2 (pins D i).val).1.1.N:ℝ)+1
  have z : ∑ i, a i ≤ (2*n:ℝ) := by unfold a;exact_mod_cast volume r pl
  have b (i) : ((task x d).2.2 (pins D i).val).1.1.width ≤ k := by
    rw [access r pl i]
    exact r.closed.stored.span _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right z (by positivity))
  rw [sum_mul]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (add_le_add_left (Nat.cast_le.mpr (b i)) 1) (by positivity))

theorem bound [NeZero n] {w : V → Fin u.1.2.1} (a : Tickets h x w B Γ U O₀) (p : 0 < δ) :
    ∑ i, max 0 (feesAt h x d D w δ (pins D i).val) ≤
      supplyTime δ n h.k (shade n u).card k := by
  have e : 2 < 9/4+δ := by linarith
  have y (i) : max 0 (feesAt h x d D w δ (pins D i).val) =
      ((task x d).2.2 (pins D i).val).1.1.charge +
      Mid.balance (9/4+δ) (h.graph.side (w i)) := by
    rw [chargeAt r pl,max_eq_right]
    exact add_nonneg (zero_le_one.trans (SparseMap.one _))
      (by unfold Mid.balance fund; apply sum_nonneg; intros; exact Mid.allot_nn e _ _ _ _)
  simp_rw [y]
  rw [sum_add_distrib]
  refine add_le_add (map_total r pl) (budget_parts h.graph w ?_ e)
  intro i j ne
  have b (i : V) : (field n u (w i) : Set (Fin n)) = B.area i :=
    (a i).area.trans (r.zones i)
  exact disjoint_left.mpr fun _ h g => Set.disjoint_left.mp (B.apart i j ne)
    ((b i) ▸ (show _ ∈ (field n u (w i) : Set (Fin n)) from h))
    ((b j) ▸ (show _ ∈ (field n u (w j) : Set (Fin n)) from g))

theorem scope [NeZero n] {w : V → Fin u.1.2.1} (a : Tickets h x w B Γ U O₀) (p : 0 < δ) :
    Scope (task x d) (feesAt h x d D w δ) (pins D) (tally s + 2*Fintype.card V + 1)
      (3*n+1) (Fintype.card V) (supplyTime δ n h.k (shade n u).card k) := by
  have h := Fintype.card_le_of_injective (pins D) r.closed.unique
  rw [Fintype.card_fin] at h
  have b : tally s ≤ n := (card_filter_le _ _).trans (by simp)
  refine ⟨?_,le_rfl,?_,by omega,le_rfl,bound r pl a p⟩
  · change (Blocks.rows d.directory).card + 2*Fintype.card V + 1 ≤ _
    rw [window_rows (x₀:=d.screen) rfl rfl,r.closed.table.height]
  change x.1.2 ≤ _
  rw [pl.width]
  omega



end NR53.Wedge.Spin.Deferred.Thaw.Fast
