import NR15.Tier.OALift
import NR15.Root.Sky
/-! The local solver's complete output suffices, without another rank test. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

variable {Z₀ : ℝ}

structure Reply (K : Matrix I I F) (h : I → I) (e : I → ℕ) (χ : I → Bool)
    (f : I → F) (ρ : I → ℕ) (x : Input F) (A : Sequence I F)
    (r : Local F) (Z₀ : ℝ) : Prop where
  flag : LexNormal K h univ f ρ A
  length : A.length + 1 = Fintype.card I
  correct : Wires.Correct e χ 0 x.2.2 A r.1
  arms : ∀ j (m : j < A.length), Stack.Lists (r.2 j) (OA.arms e h A[j].2)
  full : ((Wires.complete r.1).1.1:ℝ) ≤ Fintype.card I*Z₀
  tiny : 0 < (Wires.black r.1).1 → ((Wires.restricted r.1).1.1:ℝ) ≤ #(dark χ univ)*Z₀

theorem red_size (p : Sent e h χ S A r) (a : Rows S A) :
    (Wires.black r.1).1 ≤ #(dark χ S) := by
  let D := (range (Wires.len r.1)).filter fun j => Wires.palette r.1 j
  have lt (j : D) : j.val < A.length := by
    rw [← p.size]
    exact mem_range.mp (mem_filter.mp j.property).1
  let b := fun j : D => (⟨j.val,lt j⟩ : Fin A.length)
  have i : Function.Injective b := fun _ _ h => Subtype.ext (congrArg Fin.val h)
  rw [p.dark.2,← Fintype.card_coe]
  apply NR15.Root.Loom.shadow_count (a.indep.comp b i)
  intro j k n
  change (A[j.val]'(lt j)).1 k = 0
  by_contra m
  exact n (mem_filter.mpr ⟨by
    by_contra v
    exact m (a.space _ (List.getElem_mem (lt j)) k v),
    (p.color _ (lt j) k m).trans ((mem_filter.mp j.property).2)⟩)

theorem reply {x : Input F} {z : Label F} (p : Valid K h e χ f ρ x)
    (u : Section.Cert K h (.first S i c))
    (m : NR15.Root.Flag.slice S c ⊆ Space K h T f)
    (l : Later K (NR15.Root.Flag.slice S c) (T \ S))
    (a : Spells e (.first S i c) z)
    (v : Reply (within S K) (owner u.1 p.stars.idem) (here S e) (here S χ)
      (cut S c) (here S ρ) (ask x z) w r Z₀) :
    LexNormal K h S c ρ (w.map liftNote) ∧ Rows S (w.map liftNote) ∧
      Sent e h χ S (w.map liftNote) r ∧
      Bound r Z₀ #S #(dark χ S) (2 * #(dark χ S) + 2) := by
  have q := ask_full p u m l a
  obtain ⟨_,b⟩ := q.pin
  have t := lift_free (NR15.Flag.Ordered.TF.free q.stars q.fill b
    (show Normal _ _ _ _ _ _ from v.flag.choose_spec.ordered) v.length)
  have d := v.flag.cast p.stars
  rw [cast_full] at d
  have y := supported p.stars (show Normal K h S c ρ _ from d.choose_spec.ordered) t
  have o := lift_sent p.stars u.1 v.correct v.arms
  refine ⟨d,y,o,?_,red_size o y,?_,?_,?_⟩
  · have j := v.length
    rw [Fintype.card_coe] at j
    rw [v.correct.size]
    omega
  · intro j h
    rw [o.size] at h
    rw [(o.labels j h).2]
    exact card_image_le.trans (width d t p.graded ⟨j,h⟩)
  · simpa only [Fintype.card_coe] using v.full
  simpa only [local_dark] using v.tiny

end NR15.Tier.OA
