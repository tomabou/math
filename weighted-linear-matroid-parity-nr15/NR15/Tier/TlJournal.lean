import NR15.Tier.TkJournal
import NR53.InitLabPeriodNormalize
import NR15.Root.MdPressed
import NR15.Root.MdBallot

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
namespace Release

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {p s π : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F}
  {u v : Fin n → Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)} {z : Roll.Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
  {X : Set (Fin n)} {γ : Upper (Fin n)}

variable {m : Menu n}

open Branched.Rescan.Period

variable [NeZero n] {x : Cabinet F} {V : Grid F} {τ : Account n}
  {J : Matrix (Fin n) (Fin n) F}
  {H U : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {Y : H → FamilyOut F (Fin n)} {W : Set H}

open Spin.Fold Spin.Deferred.Mixed Spin.Deferred.Nested Branched
variable {r μ : Fin n → Fin n} {xs : List (Slip F (Fin n))} {ζ : Upper (Fin n)}

open Actual.Gauge Reduce.Peel
variable {R₀ : Reduce.Peel.State F} {fees : Mem ℤ} {κ : Replace.Packet F}

variable {l m₀ : ℤ}

open NR15.Tier.Track Postorder Branched.Restitch NR15.Root.Mid
variable {χ : Fin n → Bool} {q : Fin n → ℤ}
    {K₁ H₁ : Form F (Fin n → F)} {U₁ : Ext F (Fin n → F)}

theorem hidden_same (h : γ.Changed root r []) (e : i ∈ γ.hidden) : root i = r i := by
  obtain ⟨l,α,x,v⟩ := hidden_site e
  obtain ⟨j,u,k,_,a⟩ := x.changed h
  have w : j = k := Classical.byContradiction fun z =>
    (List.not_mem_nil ((a _ u).2.2.mpr ⟨z,.inl rfl⟩))
  exact (a _ v).1.trans (w.trans (a _ v).2.1.symm)

theorem hidden_kept {o : ℕ} {b : Bool} {k : Spin.Archive F (Fin n)}
    (h : Upper.Kept k.Known b o γ r π p s P A₀)
    (e : ∀ i ∈ γ.hidden, root i = r i) : Upper.Kept k.Known b o γ root π p s P A₀ := by
  induction h with
  | real u => exact .real u
  | cut a b c d f => exact .cut a b (fun i h => (e i h).trans (c i h)) d f
  | merge _ _ d a b => exact .merge (a fun i h => e i (.inl h)) (b fun i h => e i (.inr h)) d
  | raise _ a b c d f g h i j k u => exact .raise (u e) a b c d f g h i j k
  | @adjust _ c _ _ _ _ _ _ _ _ _ _ _ a b u =>
    exact .adjust (u fun i h => (e i h).trans (b i (c.hidden_subset h)).2.2.2.symm)
      a (fun i h => ⟨(b i h).1,(b i h).2.1,(b i h).2.2.1,rfl⟩)

theorem empty_matrix (d : Principal [] A B) : B = A := by
  have c : Spin.cross A [] = 0 := by
    ext ⟨i,h⟩ j
    simp at h
  have w := d.last
  rw [c,Matrix.mul_zero,add_zero] at w
  ext i j
  exact congrArg (fun u : Matrix (Spin.Rest ([] : List (Fin n))) (Spin.Rest []) F =>
    u ⟨i,by simp⟩ ⟨j,by simp⟩) w

theorem empty_physical (u : Upper.Display false γ root π p s P A₀ K)
    (h : Upper.Reversal γ root r π p s A₀ K 0 0 U₁ [] [] q Q A₁ K₁ H₁) :
    physical (forestForm K₁ A₁) = physical (forestForm K A₀) := by
  have d : physical (H₁.plus (forestForm K₁ A₁)) = physical (forestForm K A₀) :=
    empty_matrix h.pivoted
  ext i j
  have e : H₁.val (axis F i) (axis F j) + (forestForm K₁ A₁).val (axis F i) (axis F j) =
      (forestForm K A₀).val (axis F i) (axis F j) :=
    congrArg (fun B => B i j) d
  by_cases t : H₁.val (axis F i) (axis F j) = 0
  · rw [t,zero_add] at e
    exact e
  have v := h.residue.whereAt i j t
  exact (h.display.off v).trans (u.off v).symm

def renew (n : ℕ) (κ : Replace.Packet F) (fees : Mem ℤ) : Postorder.Job F :=
  (boundPacket n κ,fees,fun _ => false,fun _ _ => 0)

structure Renewed (root : Fin n → Fin n) (π p : Fin n → ℤ) (χ : Fin n → Bool)
    (γ : Upper (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (K : Form F (Fin n → F)) (κ κ' : Replace.Packet F) (q : Fin n → ℤ)
    (Q : FamilyOut F (Fin n)) (A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (K₁ : Form F (Fin n → F)) : Prop where
  tape : Upper.Kept (orderTag n κ').Known true 0 γ root π q (signs χ) Q A₁
  length : κ'.1 = γ.nodes
  width : κ'.2.1.1 = n
  legal : Legal q (signs χ) K₁
  blank : Blank γ.full K₁
  total : ∑ i, q i = ∑ i, p i
  board : physical (forestForm K₁ A₁) = physical (forestForm K A₀)
  outside : ∀ i ∉ γ.zone, q i = p i
  played : Played (orderTag n κ') γ.zone π
  next : Regraded (orderTag n κ) (orderTag n κ') 1 π ∅
  wide : Wide n κ'

theorem twist_empty (f : Fin n → ℤ) : twist ([]++[]) f = f := by
  funext i
  simp [twist]

set_option maxHeartbeats 1600000 in
theorem update_empty
    (tape : Upper.Kept (orderTag n κ).Known false 0 γ root π p (signs χ) P A₀)
    (len : κ.1 = γ.nodes) (feesAt : ∀ i, fees i.val = π i)
    (uniform : γ.uniform (signs χ)) (legal : Legal p (signs χ) K) (blank : Blank γ.full K)
    (wide : Wide n κ) :
    ∃ q Q A₁ K₁, Renewed root π p χ γ A₀ K κ (renew n κ fees).refreshed q Q A₁ K₁ := by
  let a := renew n κ fees
  have d : Upper.Attached a (Equiv.refl (Fin n)) false γ root π p (signs χ) P A₀ K ∅ := by
    refine ⟨tape,len,⟨feesAt,?_,fun _ h => False.elim h⟩,sign_odd _,uniform,legal,blank⟩
    intro i
    exact iff_of_false (by change ¬false = true; decide) id
  have b := tape.clean.build
  have h₀ := b.good.sound.empty
  have fee : (0:ℤ) + weight p [] = 0 := by simp [weight]
  have h : vac (K.C (term F (([] : List (Fin n)).reverse) * 1)) ≠ 0 := by
    rw [List.reverse_nil,show term F ([] : List (Fin n)) = 1 from rfl,one_mul,Form.one,map_one]
    exact one_ne_zero
  have ch : Chose ∅ γ.zone A₀ 1 := ⟨[],by simp,fun i => by simp,b.confined.one.symm⟩
  obtain ⟨φ,Z,q,Q,A₁,C,H,g,k,_⟩ := Upper.Attached.updated (I:=Fin n) d List.nodup_nil
    (fun _ e => False.elim (List.not_mem_nil e)) h₀ fee h ch
  have nil : Z = [] := List.eq_nil_iff_forall_not_mem.mpr (fun i t => ((g.reversal.mask ch i).mp t).2)
  subst Z
  have play : Played (orderTag n a.refreshed) γ.zone π := by
    refine ⟨a,Equiv.refl (Fin n),rfl,?_,?_⟩
    · intro i h
      erw [d.readable.initial γ.zone i h]
      simp
    intro o h
    exact shown_upper g.saved.taped (Nat.zero_le _) (by rwa [zero_add,← d.length])
  have next : Regraded (orderTag n κ) (orderTag n a.refreshed) 1 π ∅ := repriced d.readable
  have v := g.reversal.display
  rw [twist_empty,twist_empty] at k v
  exact ⟨q,Q,A₁,C,hidden_kept k (fun _ h => hidden_same g.reversal.changes h),len,rfl,
    v.legal,v.cross,g.reversal.total,
    empty_physical ⟨tape.clean,legal,blank⟩ g.reversal,
    fun i t => (g.outside i t).trans (twist_empty p ▸ rfl),play,next,wide_next next wide⟩

end Release
end NR53.Repair.Actual.Middle.Veil
