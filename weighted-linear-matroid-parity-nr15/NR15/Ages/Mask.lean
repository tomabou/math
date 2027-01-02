import NR15.Ages.Age

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ages


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}

open NR15.Boundary NR15.Ride

theorem mask {p : ℕ} (K Z H : Selection p) :
    let J := align K Z H
    J ∩ H = K ∩ H ∧ Guard 1 Z J Z H ∧
      J ∩ changed Z J = K ∩ changed Z J ∧ align K Z (changed Z J) = J := by
  let J := align K Z H
  have r : J ∩ H = K ∩ H := by
    ext i; simp only [J,align,mem_union,mem_sdiff,mem_inter];tauto
  have l : J ∩ changed Z J = K ∩ changed Z J := by
    ext i; simp only [J,align,changed,mem_union,mem_sdiff,mem_inter];tauto
  refine ⟨r,?_,l,?_⟩
  · change Guard 1 Z J Z H
    unfold Guard seen
    rw [visible _ K _ _ r,one_mul,← changed_card]
    exact (card_le_card (show candidates Z J Z ⊆ changed Z J from inter_subset_left)).trans
      (le_max_right _ _)
  ext i; simp only [changed,align,mem_union,mem_sdiff,mem_inter];tauto

def Tick (t : Stage F) (V W : t.Snapshot) (a : ℕ) : Prop :=
  Next t 1 V V.marks W W.marks (debit (radius t) V.live.card a)

theorem actual {J : Selection t.pairs} {T : Selection t.rows} :
    consume V J T V.marks (consume V J T X Y).marks = consume V J T X Y := by
  have h := (mask J V.marks (changed X Y)).2.2.2
  simp only [consume,observed,exchange,h]

theorem individual (q : Drop t V W) :
    Next t 1 V V.marks W W.marks (radius t*radius t*radius t) := by
  obtain ⟨ok,e,m,s,l,a⟩ := extract (t:=t) q rfl
  intro U B r v i k g pre
  have z : History t.array.matrix t.charge 1 (1*radius t*radius t)
      V V.marks W V.marks ⟨0,0,0,0,1⟩ 0 0 0 :=
    .silent (.start pre.valid) (.shrink ok e m s l a) m
  have y : Tail.pending W ≤ Tail.pending V :=
    Nat.add_le_add (by omega : W.vertices ≤ V.vertices) (card_le_card s)
  have h := pre.quiet z y (Nat.zero_le _)
  rw [← m]
  refine ⟨_,_,_,_,_,_,h,?_,?_⟩
  · simp only [Counts.append];omega
  simp only [Counts.append,energy,volume];ring_nf;omega


end NR15.Ages
