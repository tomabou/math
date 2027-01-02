import NR15.Mast.Mass

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mast

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset
open NR53.Phys NR53.Front NR53.Phys.Bands NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched.Rescan.Period
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n r t : ℕ}
  {p s π : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {a : Fin n → Fin n} {x : Cabinet F}
  {z : Roll.Layer F} {T : Fin n → FamilyOut F (Fin n)} {b₀ : Replace.Packet F} {e : ℕ}
open NR15.Flag
variable {γ : Fin n → Bool} {N R H D : ℕ}

theorem layer_lt (b : (j,r) ∈ layer N R H x i r) :
    #(layer N R H x i (r+1)) < #(layer N R H x i r) := by
  apply card_lt_card
  refine ⟨monotone_filter_right _ (fun _ _ h => ⟨h.1,h.2.1,Nat.le_of_succ_le h.2.2⟩),fun f => ?_⟩
  exact Nat.lt_irrefl r (mem_filter.mp (f b)).2.2.2

set_option maxHeartbeats 1000000 in
theorem cap (c : Level.Sound n x) (co : ∀ i, γ i = true ↔ i.val < Level.count x)
    (g : 0 < N) (q : Shelf s p h j L P) (v : ∀ i ∈ L, TrueDepth (h i))
    (z : At x r h L j) (b : ∀ i ∈ L, #(layer N R H x i r) ≤ D) :
    Cap γ (2*(H+1)) D h L := by
  induction q generalizing r D with
  | flat _ _ f _ => exact .flat fun i m => (v i m).head.mp (f i m)
  | @high p h j L P d a m _ _ _ _ t u _ _ _ ih =>
    by_cases y : #(rows γ L) ≤ 2*(H+1)
    · exact .small y
    have f (i : Fin n) (o : i ∈ L) : #(layer N R H x i (r+1)) < D :=
      (layer_lt (z.large t m co g (not_le.mp y) o)).trans_le (b i o)
    cases D with
    | zero => exact False.elim (Nat.not_lt_zero _ (f j m))
    | succ D =>
      refine .high t u ?_
      intro k a₀
      apply ih k a₀ _ (z.next c t u a₀)
      · intro i h
        exact Nat.le_of_lt_succ (f i (u.subset _ a₀ h))
      intro i hi
      have q := t.from_old i (u.subset _ a₀ hi)
      have l := u.subset _ a₀ hi
      exact ((v i l).below.pop (t.exists_at i l)).same
        ⟨q.len.symm,q.height.symm,fun m hm => (q.cells m (by rwa [q.height])).symm⟩


end NR15.Mast
