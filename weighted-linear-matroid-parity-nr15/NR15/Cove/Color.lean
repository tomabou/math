import NR15.Cove.Regular
import NR15.Pine.Equal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cove



open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest NR53.Branched.Rescan.Renew
open NR15.Root.High.Logbook NR15.Cedar
variable {P : Branched.Sheet F} {B : Raise.Batch F} {out : Raise.Done F}
  {cost : Fin p → ℤ} {R : Request F} {z₀ : Cabinet F} {u₀ : Mem Bool} {k₀ : ℕ} 
  {D : Matrix (Fin n) (Fin n) F} {X : Tableau F} {β : Spin.Structure (Fin n)}

open NR15.Laurel
variable [NeZero n] {θ : Bool}
theorem paint (g : Archived a β π x θ t)
    (b : Replayed α q x (Retie.next n t x.2) A₀) (v₀ : Forest.Economy n x.1.2.1 t) :
    Distinct n (Retie.next n t x.2) := by
  obtain ⟨_,_,_,l₀,_⟩ := g.stored
  have u : Pine.Verified n x t := ⟨_,_,_,_,_,g.length,l₀⟩
  let D := Retie.job n t x.2
  let e : Fin n ≃ Fin D.width := Equiv.refl _
  have r : Postorder.Readable D e (leafValues n x) ∅ (Middle.silent F n) :=
    ⟨fun _ => rfl,fun _ => iff_of_false Bool.false_ne_true id,fun _ h => h.elim⟩
  obtain ⟨β,q,θ,P,B,h,k⟩ := u
  have l : (D.archive e).Span 0 D.count β.zone := by
    have z := k.taped.span
    rw [Nat.zero_add,← h] at z
    exact z
  have f := r.feed (Postorder.sound l)
  have g₀ : Pine.Verified n x (Retie.next n t x.2) := by
    obtain ⟨P',g⟩ := b.kept
    exact ⟨_,_,_,_,_,b.size,g⟩
  have w : Laurel.Run (proxy x t) (proxy x (Retie.next n t x.2)) (D.session e) :=
    Laurel.build (D:=D) (e:=e) rfl (fun _ => rfl) rfl
      (Pine.rules ⟨_,_,_,_,_,h,k⟩) (Pine.rules g₀) l (Pine.rating b) f

  refine unique_color w v₀ ?_
  have a₁ : Paint (proxy x (Retie.next n t x.2)) (Branched.signs fun i : Fin n => x.1.2.1 i.val) := by
    obtain ⟨_,e⟩ := b.kept
    intro k d
    exact (dye (x:=proxy x (Retie.next n t x.2)) (k:=k) e.taped (Nat.zero_le _)
      (by rw [Nat.zero_add,← b.size];exact d)).2
  intro k d
  exact signs_same (w.color f d (fun _ _ a => a.elim) (painted g) a₁)

theorem prior_law (y : Receipt τ A w L J l v d k₀ z₀ x) :
    Forest.Economy n (prior n z₀ x).1.1.2.1 (prior n z₀ x).2 ∧
      Sorted n (prior n z₀ x).2 ∧ Reduce.Peel.Wide n (prior n z₀ x).2 := by
  obtain ⟨K,M,u,e,_⟩ := y.table
  have h := congrArg Prod.fst y.width
  obtain ⟨_,t⟩ := y.books.ready h y.typed u y.separate
  obtain ⟨_,g⟩ := Middle.detach h y.typed u y.separate y.leaf y.aligned_colors e
  have b := Middle.strip g y.holds y.twin
  have z := b.2.2.2.1
  rw [← y.aligned_colors] at t
  exact ⟨Forest.economy_of_trace (lit:=x.1.2.1) t z,
    Sorted.trim (Canopy.collected (z:=Roll.layer z₀) h) z,b.2.2.2.2.1⟩


end NR15.Cove
