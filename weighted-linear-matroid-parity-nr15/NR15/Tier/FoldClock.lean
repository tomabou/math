import NR15.Tier.FoldJump
import NR53.PartialProgram
/-! A second ordering, by increasing bottom depth, places every
ancestor before every strict descendant. It uses the same
directory and the same scatter routine as the heavy chains. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

def preceding (q : Slot x) := univ.filter fun r => First r q
def time (q : Slot x) := #(preceding q)
def priority (v : Level.Index) := tab 0 v.1 fun i =>
  (NR53.enumerate (fun j => earlier v (fun _ => 0) j i) v.1).1

theorem mem_pre : r ∈ preceding q ↔ First r q := by simp [preceding]
theorem not_pre (q : Slot x) : q ∉ preceding q := by simp [mem_pre,First]

theorem earlier_time (h : First r q) : time r < time q := by
  apply card_lt_card
  refine ⟨fun s u => mem_pre.mpr ?_,fun d => not_pre _ (d (mem_pre.mpr h))⟩
  have := mem_pre.mp u
  unfold First at *
  omega

theorem time_inj (u : time q = time r) : q = r := by
  have a : ¬First r q := fun h => (earlier_time h).ne u.symm
  have b : ¬First q r := fun h => (earlier_time h).ne u
  unfold First at *
  exact Fin.ext (by omega)

theorem before_iff : time r < time q ↔ First r q := by
  refine ⟨fun h => ?_,earlier_time⟩
  have a : ¬First q r := fun u => h.not_ge (earlier_time u).le
  have b : q.val ≠ r.val := fun t => h.ne (congrArg time (Fin.ext t).symm)
  unfold First at *
  omega

theorem time_bound (q : Slot x) : time q < (Level.directory x).1 := by
  have h : preceding q ⊂ univ := ⟨subset_univ _,fun d => not_pre _ (d (mem_univ _))⟩
  exact (card_lt_card h).trans_eq (by simp [Slot])

theorem at_time (q : Slot x) : priority (Level.directory x) q.val = time q := by
  rw [priority,tab_in _ _ q.isLt,time]
  apply Names.card
  apply names_iff _ (enumerate_spec _ _)
  intro r
  simp only [earlier,Bool.and_eq_true,decide_eq_true_eq,true_and,Bool.or_eq_true,mem_pre,First]
  rw [eq_comm (a:=lastAt (Level.directory x) q.val)]
  rfl

def rowOf (v : Level.Index) (D : Mem ℕ) := (bucket (fun _ => 0) D v.1 0).2
def queue (x : Cabinet F) := rowOf (Level.directory x) (priority (Level.directory x))

theorem queue_time (q : Slot x) : queue x (time q) = q.val := by
  rw [queue,rowOf,← at_time]
  apply bucket_where (L:=fun _ => 0) _ _ _ q.isLt
  intro j h _ v
  let r : Slot x := ⟨j,h⟩
  exact congrArg Fin.val (time_inj ((at_time q).symm.trans (v.trans (at_time r))))

theorem covers (x : Cabinet F) (d : ℕ) (u : d < (Level.directory x).1) :
    ∃ q : Slot x, time q = d := by
  let f : Slot x → Slot x := fun r => ⟨_,time_bound r⟩
  have h : Function.Injective f := fun r s e => time_inj (congrArg Fin.val e)
  obtain ⟨q,a⟩ := (Finite.injective_iff_surjective.mp h) ⟨d,u⟩
  exact ⟨q,congrArg Fin.val a⟩

end Wave
end NR15.Tier.Fold
