import NR15.Labels.Select

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Labels

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}

theorem leg (a : Layout p S n) (k : Fin p) (b : Bool) :
    a.leg (k,b) ∈ a.order V ↔ k ∈ V := by
  rw [a.real]
  constructor
  · rintro ⟨j,h,r,g⟩
    have t := congrArg Prod.fst (a.pair g)
    exact (show k = j from t).symm ▸ h
  exact fun h => ⟨k,h,b,rfl⟩

theorem subset (e : X.Perm (a.order U)) (f : Y.Perm (a.order V))
    (h : ∀ i ∈ X, i ∈ Y) : U ⊆ V := by
  intro i b
  exact (leg a i false).mp (f.mem_iff.mp
    (h _ (e.mem_iff.mpr ((leg a i false).mpr b))))

theorem size (a : Layout p S n) (V : Selection p) : (a.order V).length = 2*V.card := by
  have m (l : List (Fin p)) : (legs a.leg V l).length =
      2*(l.filter fun i => decide (i ∈ V)).length := by
    induction l with
    | nil => simp [legs]
    | cons i l t =>
      by_cases v : i ∈ V <;> simp [legs,v,t]; omega
  rw [Layout.order,m]
  have k := List.toFinset_card_of_nodup
    ((nodup_toList (univ : Finset (Fin p))).filter (fun i => decide (i ∈ V)))
  rw [← k]
  congr 2
  ext i; simp

theorem cost (q : Rates a J w L π) (e : X.Perm (a.order V)) :
    weight π X = 2*(NR53.cost w (J ∆ V) - NR53.cost w J) :=
  (e.map π).sum_eq.trans ((q.fee _).trans (fee_sum _))

theorem value (q : Rates a J w L π) (e : X.Perm (a.order V)) :
    weight π X = ∑ i ∈ V, pairFee J w i := (e.map π).sum_eq.trans (q.fee _)

theorem stable (f : X.Perm (a.order U)) (j : X ≠ []) : U ≠ ∅ := by
  intro e
  have r := f.length_eq
  rw [size,e,card_empty,mul_zero] at r
  exact j (List.eq_nil_of_length_eq_zero r)


end NR15.Labels
