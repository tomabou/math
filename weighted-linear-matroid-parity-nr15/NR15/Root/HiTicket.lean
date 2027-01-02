import NR15.Root.HiMerge
import NR15.Root.HiAgain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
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

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

open NR53.Phase
variable {B : Matrix (Fin n) (Fin n) F}

variable [NeZero n]

open NR53.Skew NR53.Skew.Hubs Matrix
open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
variable {D C G : Matrix (Fin n) (Fin n) F} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {K₀ : Grid F} {root : Fin n → Fin n}

variable {H : Form F (Fin n → F)} {b₀ : ℕ}

structure Face (n : ℕ) [NeZero n] (d : ℕ) (t : Replace.Packet F) : Prop where
  law : Proper n t
  tone : Colored n t d

theorem tone_eq {i j : Fin n} (h : tones n d i = tones n d j) : i.val < d ↔ j.val < d := by
  by_cases x : i.val < d <;> by_cases y : j.val < d <;> simp [x,y,tones,signs,rowBits] at h ⊢

theorem front_face (b : Archived a α q x θ t) (z : Marked n t t.1)
    (v : ∀ i : Fin n, x.1.2.1 i.val = true ↔ i.val < d) :
    Face n d t := by
  obtain ⟨_,_,_,e,_⟩ := b.stored
  obtain ⟨l,w⟩ := taped e.taped b.length z
  have f : (fun i : Fin n => x.1.2.1 i.val) = rowBits n d :=
    funext (fun i => Bool.eq_iff_iff.mpr ((v i).trans decide_eq_true_iff.symm))
  rw [f] at w
  exact ⟨l,fun k a i m => tone_eq (w _ a _ m).symm⟩

theorem back_face (u₀ : Supports A w L J S l τ pack α q P₀ A₀ H)
    (z : Marked n pack.1.tape pack.1.count) : Face n pack.1.rows pack.1.tape := by
  obtain ⟨e,y⟩ := taped u₀.order.kept.taped u₀.count z
  exact ⟨e,fun k a i m => tone_eq (y _ a _ m).symm⟩

theorem office_mark (e : z.1.1.1.1.1 = n) :
    (office r p z v l u x).2.2 = (copy (bundle n r p z v l u x)).2.2 := by
  rw [office,Restart.rejoin,Restart.along]
  dsimp only
  rw [sent_eq,e]
  rfl

namespace Source
variable (d₁ : Source A w L J S l u z x v τ B s α)
  (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
  (b₁ : Branched.anchored z) (c₀ : Masks u J S) (e₀ : Tight A w L J S J S)
local notation "o₁" => office r p z v l u x
local notation "Y" => Prod.fst o₁
local notation "t₀" => Restart.normalized z x
local notation "R₀" => bundle n r p z v l u x

include d₁ c₀ e₀

theorem prior :
    (R₀).2.1.1 = (Prod.fst t₀).1 := (unchanged d₁.reduce.1 c₀ e₀).1

theorem stencil :
    readable n (Refill.File.table Y) =
      cut ((o₁).2.2) (readable n (Prod.fst t₀)) := by
  have t := office_eq (x:=x) (v:=v) (l:=l) (u:=u) (r:=r) (p:=p) d₁.filed.length
  rw [t.2.1,office_mark d₁.filed.length,ready,d₁.align.raw]
  have q : readable n ((R₀).2.1) = readable n (Prod.fst t₀) := by
    rw [readable,readable,d₁.prior c₀ e₀]
  rw [q]

theorem old_face (G : Guide n f (initialArchive z) x o)
    :
    Face n depthZ (Prod.snd t₀) ∧ Shadow n f (Prod.snd t₀) (o+1) := by
  obtain ⟨β,b₁₀⟩ := d₁.reduce.2.1
  have q := G.erased d₁.reduce.2.2.2.1 (lic b₁₀)
  refine ⟨front_face b₁₀ q.new ?_,q⟩
  intro i
  rw [← d₁.prior c₀ e₀]
  exact (d₁.align.align.row i).symm.trans (iff_of_eq (congrArg (i.val < ·) d₁.align.high))

include a₀ b₁
theorem rebuild : Rebuilt A w L J S u o₁ :=
  Rebuilt.refold (U:=copy (sent (sheet r p z v l u x))) (S₀:=clips (sheet r p z v l u x))
    (after_press a₀ c₀ e₀).1 (pressOK a₀ b₁ c₀ e₀).clipped.1

theorem post_face : Face n depthZ (Refill.File.tape Y) := by
  obtain ⟨m,_,_,_,_,_,_,s⟩ := d₁.rebuild a₀ b₁ c₀ e₀
  have h : m = n := s.size.symm.trans d₁.dimensions.1
  subst m
  rw [← d₁.dimensions.2]
  exact back_face s (d₁.catalog a₀ c₀ e₀).marked

end Source
end Logbook
end NR15.Root.High
