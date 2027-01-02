import NR15.Root.MdProper
import NR15.Root.MdMeasure
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Needles
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut
omit [NeZero n] in
theorem crowded {L : Set (Fin n)}
    (e : a < #(Bands.rows (Bands.colors n m) L)) (p : 0 < N) :
    big (sort N H a) (Bands.colors n m) L := by
  refine ⟨?_,?_⟩
  · unfold Bands.colors
    rw [mass_eq]
    have o := Nat.mul_lt_mul_of_pos_right e p
    have z : (∑ i : Fin n, if m i.val = true ∧ i ∈ L then 1 else 0) =
        #(Bands.rows (Bands.colors n m) L) := by
      simp [Bands.rows,Bands.colors,and_comm]
    rw [z]
    change N*a < _
    rw [mul_comm N]
    exact o.trans_le (Nat.le_add_right ..)
  obtain ⟨i,w⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) e)
  exact ⟨i,Bands.in_rows.mp w⟩

omit [NeZero n] in
theorem tall (d : Depth n κ (heavy n κ m (sort N H a)) t)
    (p : 0 < N) : Stature n (Bands.colors n m) a t κ := by
  intro xs u i
  rw [← counted u.2,← u.1]
  apply le_trans _ (d i)
  apply card_le_card
  intro k y
  obtain ⟨e,g,f⟩ := mem_filter.mp y
  exact mem_filter.mpr ⟨e,crowded f p,g⟩

omit [NeZero n] in
theorem no_large (x : Fintype.card {i // χ i = true} ≤ a) :
    Stature n χ a t κ := by
  intro xs u i
  rw [← counted u.2,← u.1]
  have zero : ((range κ.1).filter (high κ χ a i)) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro k h
    have h₁ := (mem_filter.mp h).2.2
    apply h₁.not_ge
    refine le_trans ?_ x
    rw [Fintype.card_subtype]
    exact card_le_card (fun l e => mem_filter.mpr ⟨mem_univ _,(Bands.in_rows.mp e).2⟩)
  rw [zero,card_empty]
  exact Nat.zero_le _

section
variable {x : Wave F} {V : Mem (Pile F)}
  {r ρ : Fin x.width → Fin x.width} {γ : Upper (Fin x.width)}
  {χ : Fin x.width → Bool} {τ π : Fin x.width → ℤ}
  {U : FamilyOut F (Fin x.width)} {A : Form F (Fin x.width → F)}
  {E : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {u y : Ext F (Fin x.width → F)} {w b : ℤ} {Δ : Set (Fin x.width)}
  {Z W : List (Fin x.width)}

theorem qualify [NeZero x.width] (v : Wave.Ready x r₀ γ r ρ π τ χ U E A Δ W)
    (ri : Ripe γ) (en : Partners γ.zone)
    (h₀ : U w b u y) (a : w+weight τ W = 0)
    (h : vac (A.C (term F W.reverse * u)) ≠ 0) (ch : Chose Δ γ.zone E u)
    (c : Bands.Compact x.width x.board.2.1 x.job.1)
    (p : Peel.Padded x.width x.job.1)
    (s : Splice.Sound x.width (x.job.1,D,p₀))
    (unique : Z.Nodup) (m : ∀ i, i ∈ Z ↔ i ∈ Δ) :
    Wave.Eligible x (decorate x.width x.job.1 D p₀).columns (D.1+1) Z := by
  have g := prepared (κ:=x.job.1) v.tape ri v.length s
  exact v.eligible en h₀ a h ch c p (g.used c) g.bounded unique m

open NR15.Flag.Panel

theorem publish (e : Wave.Eligible x V d Z) :
    Splice.Sound x.width (x.job.refreshed,x.notes,x.mapAt) :=
  ⟨rfl,Pages.Compressed.survey_blocks e.valid,Pages.Compressed.survey_correct_spots e.valid⟩

theorem shelter [NeZero x.width] (e : Wave.Eligible x V (D.1+1) Z)
    (d : Relaxed x.width x.job.1 (Bands.colors x.width x.board.2.1) D (heavy x.width x.job.1 x.board.2.1 (sort N H a)) t)
    (c : x.width+H*H ≤ N) (r : 20*x.height+5 ≤ H*H) (u : x.old.1 ≤ N)
    (w : logFactor (D.1+1) ≤ 8*logFactor N)
    (b : 4*a+5+t ≤ H)
    (ls : Limits H (Z.length+2*(4*a+5+t)) s)
    (lf : Limits H (Flip.build x.flipArg).2.1.1 s) :
    Conditions x V (D.1+1) Z N H s (4*a+5+t) := by
  have y := NeZero.pos x.width
  rcases d with d|⟨d,_⟩
  · exact conditions e y c r u w _ _ (tall d (by omega)) b ls lf
  let j := Fintype.card {i // Bands.colors x.width x.board.2.1 i = true}
  have v : 4*(a+j)+5+(t-4*j) = 4*a+5+t := by dsimp only [j]; omega
  rw [← v] at ls b ⊢
  exact conditions e y c r u w _ _ (no_large (Nat.le_add_left j a)) b ls lf

end

end NR15.Root.Needles
